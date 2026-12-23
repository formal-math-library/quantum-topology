/-
The relaxed maps between vacuum sectors.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.MiddleThird
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.Interchange

/-!
# Relaxed maps between vacuum sectors

Let `δ` be an isomorphism of defects and `H₀(δ)` the map of the vacuum sectors that it induces.  The
map `b ↦ b ∘ H₀(δ)` is a bijection from the algebra of the interval `[1, 2]` of the hexagon onto the
maps of the vacuum sectors that are relaxed around the upper defect point, and from the algebra of
`[4, 5]` onto those that are relaxed around the lower one.

## Main results

* `FurtherTheory.ConformalNets.bijOn_isUpperRelaxedMap`
* `FurtherTheory.ConformalNets.bijOn_isLowerRelaxedMap`
-/

open CategoryTheory ConformalNet Set FurtherNotions.ConformalNets FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

variable {O : FieldTheoryResults.ConformalNets.Operations} {X Y : DefectObj} (δ : X ⟶ Y)

/-- Inverse isomorphisms of defects induce inverse maps of the vacuum sectors. -/
theorem vacuumFunctor_map_comp {δ : X ⟶ Y} {ε : Y ⟶ X} (h : ε ≫ δ = 𝟙 Y) :
    (O.vacuumFunctor.map δ).toCLM ∘L (O.vacuumFunctor.map ε).toCLM = .id ℂ _ := by
  have h₁ : O.vacuumFunctor.map ε ≫ O.vacuumFunctor.map δ = 𝟙 _ := by
    rw [← Functor.map_comp, h, CategoryTheory.Functor.map_id]
  exact congrArg SectorHom.toCLM h₁

/-- An operator is determined by its composite with the map that an isomorphism induces. -/
theorem comp_vacuumFunctor_map_injective :
    Function.Injective fun T : (O.vacuum Y.defect).sector.space →L[ℂ]
      (O.vacuum Y.defect).sector.space => T ∘L (O.vacuumFunctor.map δ).toCLM := fun T T' h =>
  ContinuousLinearMap.ext fun v => by
    have hv : (O.vacuumFunctor.map δ).toCLM ((O.vacuumFunctor.map (inv δ)).toCLM v) = v :=
      DFunLike.congr_fun (vacuumFunctor_map_comp (IsIso.inv_hom_id δ)) v
    rw [← hv]
    exact DFunLike.congr_fun h _

/-- **The relaxed maps around the upper point** between vacuum sectors are the `b ∘ H₀(δ)`, each for
exactly one element `b` of the interval `[1, 2]`. -/
theorem bijOn_isUpperRelaxedMap :
    BijOn (fun b => (O.vacuum Y.defect).sector.upper middleThird isUpper_middleThird b ∘L
        (O.vacuumFunctor.map δ).toCLM) univ
      {T | IsUpperRelaxedMap δ.iso (O.vacuum X.defect).sector (O.vacuum Y.defect).sector T} := by
  have hV : (O.vacuum Y.defect).sector.IsVacuum :=
    ⟨O.standard _, O.vacuumIso _, O.isBimoduleUnitary_vacuumIso _⟩
  have hl : SectorObj.lowerFunctor.map (O.vacuumFunctor.map δ) = δ :=
    (O.exists_vacuumHom δ).choose_spec.2.1
  have h (T) := linear_lower_iff δ.iso hV Y.src.isConformal Y.tgt.isConformal Y.defect.isDefect
    (vacuumFunctor_map_comp (IsIso.inv_hom_id δ)) (vacuumFunctor_map_comp (IsIso.hom_inv_id δ)) T
      fun x => ((O.vacuumFunctor.map δ).comm_lower _ _ x).trans <| by
        have hx : (O.vacuumFunctor.map δ).lower.hom outerPart.reverse x = δ.iso.hom _ x :=
          congrArg (fun ε : X ⟶ Y => ε.iso.hom _ x) hl
        rw [hx]
        rfl
  have hinj : Function.Injective fun b => (O.vacuum Y.defect).sector.upper middleThird
      isUpper_middleThird b ∘L (O.vacuumFunctor.map δ).toCLM := fun b b' hb =>
    injective_upper_of_both hV Y.src.isConformal Y.tgt.isConformal Y.defect.isDefect
      isUpper_middleThird (comp_vacuumFunctor_map_injective δ hb)
  exact ⟨fun b _ => (h _).2 ⟨b, rfl, fun b' hb => (hinj hb).symm⟩, hinj.injOn,
    fun T hT => ((h T).1 hT).exists.imp fun b hb => ⟨mem_univ b, hb.symm⟩⟩

/-- **The relaxed maps around the lower point** between vacuum sectors are the `b ∘ H₀(δ)`, each for
exactly one element `b` of the interval `[4, 5]`. -/
theorem bijOn_isLowerRelaxedMap :
    BijOn (fun b => (O.vacuum Y.defect).sector.lower middleThird.reverse
        isLower_middleThird_reverse b ∘L (O.vacuumFunctor.map δ).toCLM) univ
      {T | IsLowerRelaxedMap δ.iso (O.vacuum X.defect).sector (O.vacuum Y.defect).sector T} := by
  have hV : (O.vacuum Y.defect).sector.IsVacuum :=
    ⟨O.standard _, O.vacuumIso _, O.isBimoduleUnitary_vacuumIso _⟩
  have hu : SectorObj.upperFunctor.map (O.vacuumFunctor.map δ) = δ :=
    (O.exists_vacuumHom δ).choose_spec.1
  have h (T) := linear_upper_iff δ.iso hV Y.src.isConformal Y.tgt.isConformal Y.defect.isDefect
    (vacuumFunctor_map_comp (IsIso.inv_hom_id δ)) (vacuumFunctor_map_comp (IsIso.hom_inv_id δ)) T
      fun x => ((O.vacuumFunctor.map δ).comm_upper _ _ x).trans <| by
        have hx : (O.vacuumFunctor.map δ).upper.hom outerPart x = δ.iso.hom _ x :=
          congrArg (fun ε : X ⟶ Y => ε.iso.hom _ x) hu
        rw [hx]
        rfl
  have hinj : Function.Injective fun b => (O.vacuum Y.defect).sector.lower middleThird.reverse
      isLower_middleThird_reverse b ∘L (O.vacuumFunctor.map δ).toCLM := fun b b' hb =>
    injective_lower hV Y.src.isConformal Y.tgt.isConformal Y.defect.isDefect isUpper_middleThird
      (comp_vacuumFunctor_map_injective δ hb)
  exact ⟨fun b _ => (h _).2 ⟨b, rfl, fun b' hb => (hinj hb).symm⟩, hinj.injOn,
    fun T hT => ((h T).1 hT).exists.imp fun b hb => ⟨mem_univ b, hb.symm⟩⟩

end FurtherTheory.ConformalNets
