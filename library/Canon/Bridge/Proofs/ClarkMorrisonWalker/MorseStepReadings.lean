/-
Births, deaths, saddles and relabellings have their readings.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MorseMaps
import Canon.Bridge.Proofs.ClarkMorrisonWalker.StepReadings
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.RelabelBirthDeath
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.SaddleStep

/-!
# Readings of Morse steps and relabellings

The maps of a birth, a death, a saddle and a relabelling are those of their readings on the codes,
read between the diagrams.

## Main results

* `ClarkMorrisonWalker.hasStepReading_birth`, `hasStepReading_death`, `hasStepReading_saddle`,
  `hasStepReading_relabel`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory
open BarNatan (OrientedTangleDiagram MovieStep OrientedPlanarArcCode withActive withActiveString)
open BarNatan.OrientedPlanarArcCode (flatEnds)
open BarNatan.OrientedTangleDiagram (flat turnback circles)
open Canon.LinkHomology (DressedStep identityRelabelling)
open Canon.ClarkMorrisonWalker (mapEntry dottedMap mapEntry_dressed isSquareZero gaussianUnitI)

namespace ClarkMorrisonWalker

/-- The copy of the preimage of a state is the state. -/
theorem image_image_symm {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (B : Finset β) : (B.image e.symm).image e = B := by
  rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]

/-- A relabelling has the reading by the relabelling of the codes. -/
theorem hasStepReading_relabel {X Y : OrientedTangleDiagram []}
    (e : Fin X.numCrossings ≃ Fin Y.numCrossings) (r : Fin X.numCrossings → Fin 4)
    (π : Fin X.arcs.loops ≃ Fin Y.arcs.loops) (h : X.IsRelabelling Y e r π) :
    HasStepReading (MovieStep.relabel e r π h) := by
  intro _ _
  refine ⟨DressedStep.plain (.relabel h.relabelling), MovieStep.underlies_relabel e r π h,
    trivial, DressedStep.compat_plain h.leftColour_point, ?_, fun φ hφ => ?_⟩
  · rintro _ ⟨α, χ, β, hα, hχ, hβ, rfl⟩
    refine (isStepMap_relabel_iff h hχ).2 (congrArg (Diagram.PD.readChainMap (ω := gaussianI)) ?_)
    rw [Canon.LinkHomology.eq_id_of_isDisorientedStepMap_relabel _ rfl rfl hα,
      Canon.LinkHomology.eq_id_of_isDisorientedStepMap_relabel _ rfl rfl hβ]
    exact (Category.id_comp _).trans (Category.comp_id _)
  · obtain ⟨α, hα, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
      (R := GaussianInt) (ω := gaussianUnitI)
      (identityRelabelling X.linkCode) (isSquareZero _ _ _)
      (isSquareZero _ _ _)
    obtain ⟨β, hβ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
      (R := GaussianInt) (ω := gaussianUnitI)
      (identityRelabelling Y.linkCode) (isSquareZero _ _ _)
      (isSquareZero _ _ _)
    obtain ⟨χ, hχ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
      (R := GaussianInt) (ω := gaussianUnitI)
      h.relabelling (isSquareZero _ _ _)
      (isSquareZero _ _ _)
    refine ⟨_, ⟨α, χ, β, hα, hχ, hβ, rfl⟩, congrArg _ ?_⟩
    refine ((isStepMap_relabel_iff h hχ).1 hφ).trans
      (congrArg (Diagram.PD.readChainMap (ω := gaussianI)) ?_)
    rw [Canon.LinkHomology.eq_id_of_isDisorientedStepMap_relabel _ rfl rfl hα,
      Canon.LinkHomology.eq_id_of_isDisorientedStepMap_relabel _ rfl rfl hβ]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

section Saddle

variable {d : ℕ} {s : Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString (flatEnds s) ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j))
  {m : ℕ} (J : D.PieceRegion (withActive (flat s) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (flat s) T))) ≃
    D.SeamLoop (withActive (flat s) T))
  (hJ : D.IsRegionGluing (withActive (flat s) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (turnback s) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (turnback s) T))) ≃
    D.SeamLoop (withActive (turnback s) T))
  (hJ' : D.IsRegionGluing (withActive (turnback s) T) J')

/-- A saddle has the reading by a saddle along a band and a relabelling. -/
theorem hasStepReading_saddle :
    HasStepReading (MovieStep.act D (.saddle s) T J ν hJ J' ν' hJ') := by
  intro hX hY
  obtain ⟨b, k₁, k₂, l₁, l₂, h⟩ := D.exists_isHoleBand T J ν hJ J' ν' hJ' hX hY
  have hf : ∀ {α χ β}, (Canon.LinkHomology.MovieStep.relabel (identityRelabelling
        (D.composite (withActive (flat s) T) J ν hJ).linkCode)).IsDisorientedStepMap
        (h := isSquareZero GaussianInt gaussianUnitI _)
        (h' := isSquareZero GaussianInt gaussianUnitI _) α →
      (Canon.LinkHomology.MovieStep.saddle _ b).IsDisorientedStepMap
        (h := isSquareZero GaussianInt gaussianUnitI _)
        (h' := isSquareZero GaussianInt gaussianUnitI _) χ →
      (Canon.LinkHomology.MovieStep.relabel h.relabelling).IsDisorientedStepMap
        (h := isSquareZero GaussianInt gaussianUnitI _)
        (h' := isSquareZero GaussianInt gaussianUnitI _) β →
      ∀ a a' x, IsActEntry D T J ν hJ J' ν' hJ' MorseAllowed a a' x →
        recordHom GaussianInt gaussianI _ _ a a' x = dottedMap (mapEntry (α ≫ χ ≫ β)
          ((D.composite (withActive (flat s) T) J ν hJ).toCode.1.stateFinset a)
          ((D.composite (withActive (turnback s) T) J' ν' hJ').toCode.1.stateFinset a')) :=
    fun {α χ β} hα hχ hβ a a' x hx =>
      (recordHom_saddle D T J ν hJ J' ν' hJ' h hx (image_image_symm _ _).symm).trans
        (congrArg dottedMap ((mapEntry_dressed _ _ χ hα hβ _ _).trans
          (by rw [hχ]; rfl)).symm)
  refine ⟨⟨_, _, identityRelabelling _, .saddle _ b, h.relabelling⟩,
    MovieStep.underlies_saddle D T J ν hJ J' ν' hJ' h, trivial,
    MovieStep.compat_saddleReading D T J ν hJ J' ν' hJ' h, ?_, fun φ hφ => ?_⟩
  · rintro _ ⟨α, χ, β, hα, hχ, hβ, rfl⟩
    exact (isMorseMap_iff D T J ν hJ J' ν' hJ' (.saddle s)
      (OrientedPlanarArcCode.numCrossings_flat_turnback s) rfl (hf hα hχ hβ)).2 rfl
  · obtain ⟨α, hα, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
      (R := GaussianInt) (ω := gaussianUnitI)
      (identityRelabelling (D.composite (withActive (flat s) T) J ν hJ).linkCode)
      (isSquareZero _ _ _) (isSquareZero _ _ _)
    obtain ⟨χ, hχ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_saddle b
      (R := GaussianInt) (ω := gaussianUnitI)
      (isSquareZero _ _ _) (isSquareZero _ _ _)
    obtain ⟨β, hβ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
      (R := GaussianInt) (ω := gaussianUnitI) h.relabelling
      (isSquareZero _ _ _) (isSquareZero _ _ _)
    exact ⟨_, ⟨α, χ, β, hα, hχ, hβ, rfl⟩, congrArg _
      ((isMorseMap_iff D T J ν hJ J' ν' hJ' (.saddle s)
        (OrientedPlanarArcCode.numCrossings_flat_turnback s) rfl (hf hα hχ hβ)).1 hφ)⟩

end Saddle

section Birth

variable {d : ℕ} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [] ss) [])
  (T : ∀ j, OrientedTangleDiagram (ss j)) (b : Bool)
  {m : ℕ} (J : D.PieceRegion (withActive (circles 0 Fin.elim0) T) → Fin m)
  (ν : Fin (Fintype.card (D.SeamLoop (withActive (circles 0 Fin.elim0) T))) ≃
    D.SeamLoop (withActive (circles 0 Fin.elim0) T))
  (hJ : D.IsRegionGluing (withActive (circles 0 Fin.elim0) T) J)
  {m' : ℕ} (J' : D.PieceRegion (withActive (circles 1 fun _ => b) T) → Fin m')
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive (circles 1 fun _ => b) T))) ≃
    D.SeamLoop (withActive (circles 1 fun _ => b) T))
  (hJ' : D.IsRegionGluing (withActive (circles 1 fun _ => b) T) J')

/-- A birth has the reading by the birth of a free circle and a relabelling. -/
theorem hasStepReading_birth :
    HasStepReading (MovieStep.act D (.birth b) T J ν hJ J' ν' hJ') := by
  intro _ _
  have hf : ∀ {α χ β}, (Canon.LinkHomology.MovieStep.relabel (identityRelabelling
        (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).linkCode)).IsDisorientedStepMap
        (h := isSquareZero GaussianInt gaussianUnitI _)
        (h' := isSquareZero GaussianInt gaussianUnitI _) α →
      (Canon.LinkHomology.MovieStep.birth
        (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).linkCode).IsDisorientedStepMap
        (h := isSquareZero GaussianInt gaussianUnitI _)
        (h' := isSquareZero GaussianInt gaussianUnitI _) χ →
      (Canon.LinkHomology.MovieStep.relabel
        (D.bornRelabelling T b J ν hJ J' ν' hJ')).IsDisorientedStepMap
        (h := isSquareZero GaussianInt gaussianUnitI _)
        (h' := isSquareZero GaussianInt gaussianUnitI _) β →
      ∀ a a' x, IsActEntry D T J ν hJ J' ν' hJ' MorseAllowed a a' x →
        recordHom GaussianInt gaussianI _ _ a a' x = dottedMap (mapEntry (α ≫ χ ≫ β)
          ((D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).toCode.1.stateFinset a)
          ((D.composite (withActive (circles 1 fun _ => b) T) J' ν' hJ').toCode.1.stateFinset
            a')) :=
    fun {α χ β} hα hχ hβ a a' x hx =>
      (recordHom_birth D T b J ν hJ J' ν' hJ' hx (image_image_symm _ _).symm).trans
        (congrArg dottedMap ((mapEntry_dressed _ _ χ hα hβ _ _).trans
          (by rw [hχ]; rfl)).symm)
  refine ⟨⟨_, _, identityRelabelling _, .birth _, D.bornRelabelling T b J ν hJ J' ν' hJ'⟩,
    MovieStep.underlies_birth D T b J ν hJ J' ν' hJ', trivial,
    MovieStep.compat_birthReading D T b J ν hJ J' ν' hJ', ?_, fun φ hφ => ?_⟩
  · rintro _ ⟨α, χ, β, hα, hχ, hβ, rfl⟩
    exact (isMorseMap_iff D T J ν hJ J' ν' hJ' (.birth b) rfl rfl (hf hα hχ hβ)).2 rfl
  · obtain ⟨α, hα, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
      (R := GaussianInt) (ω := gaussianUnitI)
      (identityRelabelling (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).linkCode)
      (isSquareZero _ _ _) (isSquareZero _ _ _)
    obtain ⟨χ, hχ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_birth
      (R := GaussianInt) (ω := gaussianUnitI)
      (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).linkCode
      (isSquareZero _ _ _) (isSquareZero _ _ _)
    obtain ⟨β, hβ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
      (R := GaussianInt) (ω := gaussianUnitI)
      (D.bornRelabelling T b J ν hJ J' ν' hJ')
      (isSquareZero _ _ _) (isSquareZero _ _ _)
    exact ⟨_, ⟨α, χ, β, hα, hχ, hβ, rfl⟩, congrArg _
      ((isMorseMap_iff D T J ν hJ J' ν' hJ' (.birth b) rfl rfl (hf hα hχ hβ)).1 hφ)⟩

/-- A death has the reading by a relabelling and the death of a free circle. -/
theorem hasStepReading_death :
    HasStepReading (MovieStep.act D (.death b) T J' ν' hJ' J ν hJ) := by
  intro _ _
  have hf : ∀ {α χ β}, (Canon.LinkHomology.MovieStep.relabel
        (Canon.LinkDiagram.Relabelling.between
          (identityRelabelling
            (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).linkCode.addCircle)
          (D.bornRelabelling T b J ν hJ J' ν' hJ'))).IsDisorientedStepMap
        (h := isSquareZero GaussianInt gaussianUnitI _)
        (h' := isSquareZero GaussianInt gaussianUnitI _) α →
      (Canon.LinkHomology.MovieStep.death
        (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).linkCode).IsDisorientedStepMap
        (h := isSquareZero GaussianInt gaussianUnitI _)
        (h' := isSquareZero GaussianInt gaussianUnitI _) χ →
      (Canon.LinkHomology.MovieStep.relabel
        (identityRelabelling
          (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).linkCode)
          ).IsDisorientedStepMap
        (h := isSquareZero GaussianInt gaussianUnitI _)
        (h' := isSquareZero GaussianInt gaussianUnitI _) β →
      ∀ a a' x, IsActEntry D T J' ν' hJ' J ν hJ MorseAllowed a a' x →
        recordHom GaussianInt gaussianI _ _ a a' x = dottedMap (mapEntry (α ≫ χ ≫ β)
          ((D.composite (withActive (circles 1 fun _ => b) T) J' ν' hJ').toCode.1.stateFinset a)
          ((D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).toCode.1.stateFinset a')) :=
    fun {α χ β} hα hχ hβ a a' x hx =>
      (recordHom_death D T b J ν hJ J' ν' hJ' hx (image_image_symm _ _).symm).trans
        (congrArg dottedMap ((mapEntry_dressed _ _ χ hα hβ _ _).trans
          (by rw [hχ]; rfl)).symm)
  refine ⟨⟨_, _, Canon.LinkDiagram.Relabelling.between
      (identityRelabelling
        (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).linkCode.addCircle)
      (D.bornRelabelling T b J ν hJ J' ν' hJ'), .death _, identityRelabelling _⟩,
    MovieStep.underlies_death D T b J ν hJ J' ν' hJ', trivial,
    MovieStep.compat_deathReading D T b J ν hJ J' ν' hJ', ?_, fun φ hφ => ?_⟩
  · rintro _ ⟨α, χ, β, hα, hχ, hβ, rfl⟩
    exact (isMorseMap_iff D T J' ν' hJ' J ν hJ (.death b) rfl rfl (hf hα hχ hβ)).2 rfl
  · obtain ⟨α, hα, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
      (R := GaussianInt) (ω := gaussianUnitI)
      (Canon.LinkDiagram.Relabelling.between
        (identityRelabelling
          (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).linkCode.addCircle)
        (D.bornRelabelling T b J ν hJ J' ν' hJ'))
      (isSquareZero _ _ _) (isSquareZero _ _ _)
    obtain ⟨χ, hχ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_death
      (R := GaussianInt) (ω := gaussianUnitI)
      (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).linkCode
      (isSquareZero _ _ _) (isSquareZero _ _ _)
    obtain ⟨β, hβ, -⟩ := Canon.LinkHomology.MovieStep.exists_isDisorientedStepMap_relabel
      (R := GaussianInt) (ω := gaussianUnitI)
      (identityRelabelling (D.composite (withActive (circles 0 Fin.elim0) T) J ν hJ).linkCode)
      (isSquareZero _ _ _) (isSquareZero _ _ _)
    exact ⟨_, ⟨α, χ, β, hα, hχ, hβ, rfl⟩, congrArg _
      ((isMorseMap_iff D T J' ν' hJ' J ν hJ (.death b) rfl rfl (hf hα hχ hβ)).1 hφ)⟩

end Birth

end ClarkMorrisonWalker
