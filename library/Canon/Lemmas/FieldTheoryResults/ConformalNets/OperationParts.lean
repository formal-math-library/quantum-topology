/-
The components of a choice of operations of the 3-category of conformal nets.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.FusionExists
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalFunctoriality
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalHalves
import Canon.Lemmas.FieldTheoryResults.ConformalNets.HorizontalRealisation
import Canon.Lemmas.FieldTheoryResults.ConformalNets.IdentityLaws
import Canon.Lemmas.FieldTheoryResults.ConformalNets.VerticalExistence
import Canon.FieldTheoryResults.ConformalNets.Fused

/-!
# The components of the operations

Each component of a choice of operations exists on its own: a fusion of two defects on separable
spaces, a vacuum sector on a given standard form, and vertical and horizontal fusions of sectors
over given standard forms, with their identifications.

## Main results

* `FieldTheoryResults.ConformalNets.exists_separable_fusion`: a fusion of defects on separable spaces.
* `FieldTheoryResults.ConformalNets.exists_verticalFusion`,
  `FieldTheoryResults.ConformalNets.exists_horizontalFusion_over`: fusions
  of sectors over given standard forms, with their identifications.
-/

open CategoryTheory VonNeumannAlgebra ConformalNet

noncomputable section

namespace FieldTheoryResults.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

open BiInterval (standard)

variable {A B C : FiniteNet}

/-- Two defects over a finite middle net have a fusion on separable spaces. -/
theorem exists_separable_fusion (D : Defect A B) (E : Defect B C) :
    ∃ F : BicolouredNet A.net C.net, Nonempty (BicolouredNet.Fusion D.net E.net F) ∧
      ∀ I, TopologicalSpace.SeparableSpace (F.alg I).space := by
  have := D.separable standard
  have := E.separable standard
  obtain ⟨H, hH⟩ := exists_isVacuum D
  obtain ⟨K, hK⟩ := exists_isVacuum E
  have hHs := separableSpace_of_isVacuum hH
  have hKs := separableSpace_of_isVacuum hK
  have := B.isConformal.separable gluingInterval
  obtain ⟨S⟩ := nonempty_standardForm (B.net.alg gluingInterval).alg
  obtain ⟨R⟩ := S.nonempty_relativeTensorProduct H.firstBimodule K.secondBimodule
  let G : Sector.Gluing H K := ⟨S, R⟩
  obtain ⟨j, hj⟩ := exists_conjugation G.space
  have : TopologicalSpace.SeparableSpace S.space := S.separableSpace
  have : TopologicalSpace.SeparableSpace H.firstBimodule.space := hHs
  have : TopologicalSpace.SeparableSpace K.secondBimodule.space := hKs
  exact ⟨fusionNet G hj A.isConformal C.isConformal D.isDefect E.isDefect,
    nonempty_fusion G hj A.isConformal C.isConformal D.isDefect E.isDefect hH hK,
    fun _ => R.separableSpace⟩

/-- A vacuum sector on a given standard form, with its identification. -/
theorem exists_vacuum_identified (D : Defect A B) (S : StandardForm (D.net.alg standard).alg) :
    ∃ (V : DefectSector D D) (u : S.space ≃ₗᵢ[ℂ] V.sector.space),
      IsBimoduleUnitary S.toBimodule V.sector.toBimodule u := by
  obtain ⟨V, u, hu⟩ := exists_defectSector_vacuum S
  obtain ⟨U, hU⟩ := exists_unitary_of_iso u hu
  exact ⟨V, U, fun x v => by rw [hU, hU]; exact DFunLike.congr_fun (u.hom.comp_left x) v,
    fun y v => by rw [hU, hU]; exact DFunLike.congr_fun (u.hom.comp_right y) v⟩

/-- A vertical fusion over a given standard form, with its identification. -/
theorem exists_verticalFusion {D E F : Defect A B} (S : StandardForm (E.net.alg standard).alg)
    (H : DefectSector D E) (K : DefectSector E F) :
    ∃ L : DefectSector D F, Nonempty (VerticalFusion S H.sector K.sector L.sector) := by
  obtain ⟨L, r, hr⟩ := exists_defectSector_fusion S H K
  obtain ⟨U, hU⟩ := exists_unitary_of_iso r.iso hr
  exact ⟨L, ⟨⟨r.product, U,
    fun x v => by rw [hU, hU]; exact DFunLike.congr_fun (r.iso.hom.comp_left x) v,
    fun y v => by rw [hU, hU]; exact DFunLike.congr_fun (r.iso.hom.comp_right y) v⟩⟩⟩

/-- A horizontal fusion over a given standard form of the middle net, with its identification. -/
theorem exists_horizontalFusion_over {D₁ E₁ : Defect A B} {D₂ E₂ : Defect B C}
    {F₁ F₂ : Defect A C}
    (S : StandardForm (B.net.alg gluingInterval).alg)
    (φ : BicolouredNet.Fusion D₁.net D₂.net F₁.net)
    (ψ : BicolouredNet.Fusion E₁.net E₂.net F₂.net)
    (H : DefectSector D₁ E₁) (K : DefectSector D₂ E₂) :
    ∃ L : DefectSector F₁ F₂,
      Nonempty (HorizontalFusion S φ ψ H.sector K.sector L.sector) := by
  obtain ⟨L, hL⟩ := exists_defectSector_horizontal φ ψ H K
  obtain ⟨R⟩ := S.nonempty_relativeTensorProduct H.sector.firstBimodule K.sector.secondBimodule
  obtain ⟨U, hU⟩ := exists_isRealisedBy hL (⟨S, R⟩ : Sector.Gluing H.sector K.sector)
  exact ⟨L, ⟨⟨R, U, isHorizontalFusionUnitary_of_halves hU A.isConformal C.isConformal D₁.isDefect
    D₂.isDefect E₁.isDefect E₂.isDefect⟩⟩⟩

end FieldTheoryResults.ConformalNets

end
