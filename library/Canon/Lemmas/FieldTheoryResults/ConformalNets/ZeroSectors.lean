/-
Zero sectors, functorially and in horizontal fusions.
-/
import Canon.Lemmas.ConformalNet.ZeroDefect
import Canon.FieldTheoryResults.ConformalNets.Operations

/-!
# Zero sectors

Sectors may be replaced by the zero sectors between the same defects, functorially. A sector fused
horizontally with a zero sector gives a zero sector.

## Main definitions

* `FieldTheoryResults.ConformalNets.zeroSectors`: sectors replaced by zero sectors.
* `FieldTheoryResults.ConformalNets.zeroHorizontalFusion`: a horizontal fusion with a zero factor.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- The zero sector between the defects of a sector. -/
abbrev zeroObj (H : SectorObj) : SectorObj :=
  ⟨H.src, H.tgt, H.upper, H.lower, ⟨ZeroDefect.zeroSector _ _,
    inferInstanceAs (TopologicalSpace.SeparableSpace (EuclideanSpace ℂ (Fin 0)))⟩⟩

/-- Any two operators between zero sectors are equal. -/
theorem eq_of_zeroObj {H K : SectorObj}
    (T U : (zeroObj H).sector.sector.space →L[ℂ] (zeroObj K).sector.sector.space) : T = U :=
  ContinuousLinearMap.ext fun _ => Subsingleton.elim (α := EuclideanSpace ℂ (Fin 0)) _ _

/-- Sectors replaced by zero sectors between the same defects, as a functor. -/
def zeroSectors : SectorObj ⥤ SectorObj where
  obj := zeroObj
  map {H K} f :=
    ({ src := f.src
       tgt := f.tgt
       upper := f.upper
       lower := f.lower
       toCLM := 0
       comm_white := fun _ _ _ => eq_of_zeroObj _ _
       comm_black := fun _ _ _ => eq_of_zeroObj _ _
       comm_upper := fun _ _ _ => eq_of_zeroObj _ _
       comm_lower := fun _ _ _ => eq_of_zeroObj _ _ } : SectorHom (zeroObj H) (zeroObj K))
  map_id _ := SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (eq_of_zeroObj _ _)
  map_comp _ _ := SectorHom.ext rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (eq_of_zeroObj _ _)

/-- **A horizontal fusion with a zero factor is zero.** -/
def zeroHorizontalFusion {A B C : Net} {D₁ E₁ : BicolouredNet A B} {D₂ E₂ : BicolouredNet B C}
    {F₁ F₂ : BicolouredNet A C} (S : StandardForm (B.alg gluingInterval).alg)
    (φ : BicolouredNet.Fusion D₁ D₂ F₁) (ψ : BicolouredNet.Fusion E₁ E₂ F₂) (H : Sector D₁ E₁)
    (K : Sector D₂ E₂) (h : Subsingleton H.space ∨ Subsingleton K.space) :
    HorizontalFusion S φ ψ H K (ZeroDefect.zeroSector F₁ F₂) where
  product := ZeroDefect.zeroProduct S H.firstBimodule K.secondBimodule
    (ZeroDefect.zeroBimodule _ _) (inferInstance : Subsingleton ZeroDefect.Z0) h
  iso := LinearIsometryEquiv.refl ℂ _
  isHorizontalFusionUnitary :=
    ⟨fun _ _ _ _ _ _ _ => Subsingleton.elim (α := ZeroDefect.Z0) _ _,
      fun _ _ _ _ _ => Subsingleton.elim (α := ZeroDefect.Z0) _ _,
      fun _ _ _ _ _ _ _ => Subsingleton.elim (α := ZeroDefect.Z0) _ _,
      fun _ _ _ _ _ => Subsingleton.elim (α := ZeroDefect.Z0) _ _,
      fun _ _ _ _ _ _ _ => Subsingleton.elim (α := ZeroDefect.Z0) _ _,
      fun _ _ _ _ _ => Subsingleton.elim (α := ZeroDefect.Z0) _ _⟩

end FieldTheoryResults.ConformalNets

end
