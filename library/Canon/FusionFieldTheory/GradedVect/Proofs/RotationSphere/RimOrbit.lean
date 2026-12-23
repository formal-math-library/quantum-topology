/-
The orbit loop of a theory read on moving cells with moving boundaries.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.CellMap
import Canon.FusionFieldTheory.GradedVect.Proofs.RotationSphere.Curves
import Canon.Lemmas.FusionFieldTheory.Rotation.FibreMap
import Canon.FusionFieldTheory.Proofs.RotationSphere.RimEvaluation

/-!
# The orbit loop on moving cells

A family of cells of bordisms with a frame of the plane, with their boundaries joined by a
homotopy to products of coloured curves with the interval, evaluates the homotopy fibre over a
theory without colours in cells with moving boundary. When rotations exchange the base cell for
the start of a deformation of cells to it, the orbit of a point, read at the base cell, is
homotopic to a constant through cells whose boundary follows the deformation.

* `FusionFieldTheory.RotationSphere.rimEvaluation`: evaluation with moving boundary.
* `FusionFieldTheory.RotationSphere.baseEvaluation`: the fibre at the base cell.
* `FusionFieldTheory.RotationSphere.exists_homotopy_orbit_rim`: the loop along the deformation.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  Canon.Bordism
open CobordismLow.Local (Index Diagram corep)
open CobordismLow.Opens (fieldBord)
open CobordismLow.Slices (Directions colouredFields forgetLast)
open FusionFieldTheory.TwoDim

noncomputable section

namespace FusionFieldTheory.RotationSphere

attribute [local instance] directionAction continuousSMul_directions framesModObj framesIsModHom
  planeFramesModObj planeFramesIsModHom colouredFieldsModObj colouredFieldsIsModHom

variable (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2) {i : Index 2} {S : SSet.{0}}
  (cell : S ⟶ (fieldBord (frameType 2 2)).obj i)

/-- Theories evaluated on a family of cells. -/
def cellEvaluation :
    coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C) ⊗ S ⟶
      coherentNat (corep i) (Functor.uncurry.obj C) :=
  coherentNat.pair (CobordismLow.Local.cellMap cell).app
    (fun _ _ f ↦ (CobordismLow.Local.cellMap cell).naturality f) _

variable {D : Diagram 2} (γ : D ⟶ corep i)
  (bdry : ∀ d, D.obj d ⊗ S ⟶ (colouredFields Directions).obj d)
  (hbdry : ∀ (d d' : Index 2) (f : d ⟶ d'),
    D.map f ▷ S ≫ bdry d' = bdry d ≫ (colouredFields Directions).map f)
  (rim : ∀ d, D.obj d ⊗ (S ⊗ Δ[1]) ⟶ (fieldBord (frameType 2 2)).obj d)
  (hrim : ∀ (d d' : Index 2) (f : d ⟶ d'),
    D.map f ▷ (S ⊗ Δ[1]) ≫ rim d' = rim d ≫ (fieldBord (frameType 2 2)).map f)
  (hrim₀ : ∀ d, D.obj d ◁ SSet.ι₀ ≫ rim d =
    γ.app d ▷ S ≫ (CobordismLow.Local.cellMap cell).app d)
  (hrim₁ : ∀ d, D.obj d ◁ SSet.ι₁ ≫ rim d = bdry d ≫ fieldProduct.app d)

include hrim₀ in
/-- The values along the homotopy start at the boundaries of the values on cells. -/
theorem whiskerLeft_ι₀_pair :
    coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C) ◁ SSet.ι₀ ≫
        coherentNat.pair rim hrim _ =
      cellEvaluation C cell ≫ coherentNat.precomp γ _ := by
  have h := fun d d' (f : d ⟶ d') ↦ show D.map f ▷ S ≫ (γ.app d' ▷ S ≫
      (CobordismLow.Local.cellMap cell).app d') = (γ.app d ▷ S ≫
      (CobordismLow.Local.cellMap cell).app d) ≫ (fieldBord (frameType 2 2)).map f by
    rw [← hrim₀, ← hrim₀, ← whisker_exchange_assoc, hrim, Category.assoc]
  rw [cellEvaluation, pair_precomp _ _ γ _ h fun d ↦ rfl,
    whiskerLeft_pair SSet.ι₀ rim hrim _ h hrim₀]

include hrim₁ in
/-- The values along the homotopy end at the values of the restriction. -/
theorem whiskerLeft_ι₁_pair :
    coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C) ◁ SSet.ι₁ ≫
        coherentNat.pair rim hrim _ =
      restrictFields C ▷ S ≫ coherentNat.pair bdry hbdry _ := by
  have h := fun d d' (f : d ⟶ d') ↦ show D.map f ▷ S ≫ (bdry d' ≫ fieldProduct.app d') =
      (bdry d ≫ fieldProduct.app d) ≫ (fieldBord (frameType 2 2)).map f by
    rw [← Category.assoc, hbdry, Category.assoc, Category.assoc, fieldProduct.naturality]
  rw [restrictFields, precomp_pair bdry hbdry fieldProduct _ h fun _ ↦ rfl,
    whiskerLeft_pair SSet.ι₁ rim hrim _ h hrim₁]

/-- **Evaluation on cells with moving boundary.** -/
def rimEvaluation :
    coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C) ⊗ S ⟶
      hoPullback (coherentNat.precomp γ (Functor.uncurry.obj C)) (𝟙 _) :=
  rimCell (coherentNat.pair rim hrim _) (restrictFields C) (cellEvaluation C cell)
    (coherentNat.pair bdry hbdry _) _ (whiskerLeft_ι₀_pair C cell γ rim hrim hrim₀)
    (whiskerLeft_ι₁_pair C bdry hbdry rim hrim hrim₁)

/-- Its boundary is the value of the restriction on the curves. -/
theorem rimEvaluation_snd :
    rimEvaluation C cell γ bdry hbdry rim hrim hrim₀ hrim₁ ≫ hoPullback.snd _ (𝟙 _) =
      restrictFields C ▷ S ≫ coherentNat.pair bdry hbdry _ :=
  rimCell_snd _ _ _ _ _ _ _

variable (u : (coherentNat (forgetLast ⋙ fieldBord (frameType 1 1)) (Functor.uncurry.obj C)) _⦋0⦌)
  (s₀ : S _⦋0⦌)

/-- **The fibre evaluated at the base cell.** -/
def baseEvaluation :
    fieldsFibre C u ⟶ hoPullback
      (hoPullback.snd (coherentNat.precomp γ (Functor.uncurry.obj C)) (𝟙 _))
      (SSet.const ((boundaryFamily ((forgetColourTheory C).app (op ⦋0⦌) u)
        (coherentNat.pair bdry hbdry _)).app (op ⦋0⦌) s₀) : Δ[0] ⟶ _) :=
  fixedEndEvaluation (restrictFields C) _ (rimEvaluation C cell γ bdry hbdry rim hrim hrim₀ hrim₁)
    (coherentNat.pair bdry hbdry _) _
    (rimEvaluation_snd C cell γ bdry hbdry rim hrim hrim₀ hrim₁) s₀

/-- **The orbit loop read on moving cells**: it is homotopic to the constant at its point through
cells whose boundary follows the values of the theory without colours on the deformation. -/
theorem exists_homotopy_orbit_rim (spin : planeRotations ⊗ Δ[1] ⟶ S)
    (hspin : SSet.ι₁ ≫ spin = SSet.const s₀)
    (hcell : ∀ (c : SimplexCategoryᵒᵖ) (g : planeRotations.obj c),
      smulApp planeRotations ((fieldBord (frameType 2 2)).obj i) (invApp planeRotations g)
          (cell.app c ((SSet.const s₀ : planeRotations ⟶ S).app c g)) =
        cell.app c ((SSet.ι₀ ≫ spin).app c g))
    (hmove : ∀ (d : Index 2) (c : SimplexCategoryᵒᵖ) (g : planeRotations.obj c)
      (x : (D.obj d).obj c), smulApp planeRotations ((colouredFields Directions).obj d)
          (invApp planeRotations g)
          ((bdry d).app c (x, (SSet.const s₀ : planeRotations ⟶ S).app c g)) =
        (bdry d).app c (x, (SSet.ι₀ ≫ spin).app c g))
    (hrimMove : ∀ (d : Index 2) (c : SimplexCategoryᵒᵖ) (g : planeRotations.obj c)
      (x : (D.obj d).obj c) (t : (Δ[1] : SSet.{0}).obj c),
      smulApp planeRotations ((fieldBord (frameType 2 2)).obj d) (invApp planeRotations g)
          ((rim d).app c (x, ((SSet.const s₀ : planeRotations ⟶ S).app c g, t))) =
        (rim d).app c (x, ((SSet.ι₀ ≫ spin).app c g, t)))
    (z : (fieldsFibre C u) _⦋0⦌) :
    letI := fieldsFibreModObj C u
    ∃ H : planeRotations ⊗ Δ[1] ⟶
        hoPullback (hoPullback.snd (coherentNat.precomp γ (Functor.uncurry.obj C)) (𝟙 _)) (𝟙 _),
      SSet.ι₀ ≫ H =
          (orbitAt planeRotations z ≫
            baseEvaluation C cell γ bdry hbdry rim hrim hrim₀ hrim₁ u s₀) ≫
              fixedEndIncl _ _ ∧
      SSet.ι₁ ≫ H = SSet.const
          ((baseEvaluation C cell γ bdry hbdry rim hrim hrim₀ hrim₁ u s₀).app (op ⦋0⦌) z) ≫
            fixedEndIncl _ _ ∧
      H ≫ hoPullback.snd _ (𝟙 _) = spin ≫ boundaryFamily
        ((forgetColourTheory C).app (op ⦋0⦌) u) (coherentNat.pair bdry hbdry _) := by
  let _ := planeTheoryModObj C
  let _ := fieldTheoryModObj C
  have hq := isModHom_restrictFields C
  let r := (forgetColourTheory C).app (op ⦋0⦌) u
  have hr := smulApp_forgetColourTheory_vertex C u
  let _ := fieldsFibreModObj C u
  have hfst : IsModHom planeRotations (hoPullback.fst (restrictFields C)
      (SSet.const r : Δ[0] ⟶ _)) :=
    isModHom_fixedVertexFibre_fst (restrictFields C) r hr
  let _ := CobordismLow.pathModObj planeRotations
    (coherentNat (colouredFields Directions) (Functor.uncurry.obj C))
  have hpath : IsModHom planeRotations
      (hoPullback.path (restrictFields C) (SSet.const r : Δ[0] ⟶ _)) := by
    let _ := pointModObj planeRotations
    have := isModHom_const_of_fixed r hr
    exact Rotation.isModHom_hoPullback_path (G := planeRotations) _ _
  have hnat : ∀ {c c' : SimplexCategoryᵒᵖ} (b : c ⟶ c') (g : planeRotations.obj c),
      S.map b ((SSet.const s₀ : planeRotations ⟶ S).app c g) =
        (SSet.const s₀ : planeRotations ⟶ S).app c' (planeRotations.map b g) :=
    fun b g ↦ (NatTrans.naturality_apply (SSet.const s₀ : planeRotations ⟶ S) b g).symm
  have hnat' : ∀ {c c' : SimplexCategoryᵒᵖ} (b : c ⟶ c') (g : planeRotations.obj c),
      S.map b ((SSet.ι₀ ≫ spin).app c g) = (SSet.ι₀ ≫ spin).app c' (planeRotations.map b g) :=
    fun b g ↦ (NatTrans.naturality_apply (SSet.ι₀ ≫ spin) b g).symm
  have hp : ∀ (c : SimplexCategoryᵒᵖ) (g : planeRotations.obj c)
      (y : (coherentNat (colouredFields Directions) (Functor.uncurry.obj C)).obj c),
      (coherentNat.pair bdry hbdry _).app c
          (smulApp planeRotations _ g y, (SSet.const s₀ : planeRotations ⟶ S).app c g) =
        (coherentNat.pair bdry hbdry _).app c (y, (SSet.ι₀ ≫ spin).app c g) := fun c g y ↦
    pair_app_translate planeRotations bdry hbdry g _ _ (fun d c' b x ↦ by
      rw [hnat, hnat']; exact hmove d c' _ x) y
  have he : ∀ (c : SimplexCategoryᵒᵖ) (g : planeRotations.obj c)
      (w : (coherentNat (fieldBord (frameType 2 2)) (Functor.uncurry.obj C)).obj c),
      (rimEvaluation C cell γ bdry hbdry rim hrim hrim₀ hrim₁).app c
          (smulApp planeRotations _ g w, (SSet.const s₀ : planeRotations ⟶ S).app c g) =
        (rimEvaluation C cell γ bdry hbdry rim hrim hrim₀ hrim₁).app c
          (w, (SSet.ι₀ ≫ spin).app c g) := fun c g w ↦ by
    refine rimCell_app_eq _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ fun c' b t ↦ ?_
    · refine pair_app_translate planeRotations _ _ g _ _ (fun d c' b x ↦ ?_) w
      rw [hnat, hnat']
      refine ((isModHom_iff_smulApp _ _ _ _).1 (planeFramesIsModHom _ _ x) c' _ _).symm.trans ?_
      exact congrArg (((fieldBord (frameType 2 2)).map x).app c') (hcell c' _)
    · exact (congrArg (fun y ↦ (coherentNat.pair bdry hbdry _).app c
        (y, (SSet.const s₀ : planeRotations ⟶ S).app c g))
        ((isModHom_iff_smulApp _ _ _ (restrictFields C)).1 hq c g w)).trans (hp c g _)
    · rw [map_smulApp]
      refine pair_app_translate planeRotations rim hrim (planeRotations.map b g)
        (S.map b ((SSet.const s₀ : planeRotations ⟶ S).app c g), t)
        (S.map b ((SSet.ι₀ ≫ spin).app c g), t) (fun d c'' b' x ↦ ?_) _
      show smulApp _ _ _ ((rim d).app c'' (x, (S.map b' (S.map b _), (Δ[1] : SSet.{0}).map b' t))) =
        (rim d).app c'' (x, (S.map b' (S.map b _), (Δ[1] : SSet.{0}).map b' t))
      rw [hnat, hnat', hnat, hnat']
      exact hrimMove d c'' _ x _
  obtain ⟨L, hL₀, hL₁, hL⟩ := exists_homotopy_orbit_fibreFamily (restrictFields C) r
    (rimEvaluation C cell γ bdry hbdry rim hrim hrim₀ hrim₁) (coherentNat.pair bdry hbdry _) _
    (rimEvaluation_snd C cell γ bdry hbdry rim hrim hrim₀ hrim₁) hpath hr
    (𝟙 planeRotations) (SSet.const s₀) (SSet.ι₀ ≫ spin) he hp z s₀ spin rfl hspin
  refine ⟨L, hL₀.trans ?_, hL₁.trans ?_, hL⟩
  · rw [Category.id_comp, Category.assoc, baseEvaluation, fixedEndEvaluation_incl,
      ← Category.assoc, comp_lift, Category.comp_id, SSet.comp_const]
  · rw [baseEvaluation, SSet.const_comp]
    refine congrArg SSet.const ?_
    refine Eq.trans ?_ (congrArg (fun ψ ↦ ψ.app (op ⦋0⦌) z)
      (fixedEndEvaluation_incl (restrictFields C) r _ _ _
        (rimEvaluation_snd C cell γ bdry hbdry rim hrim hrim₀ hrim₁) s₀)).symm
    refine congrArg (fun v ↦ (fibreFamily (restrictFields C) r _ _ _ _).app (op ⦋0⦌) (z, v)) ?_
    change s₀ = S.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op s₀
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]

end FusionFieldTheory.RotationSphere
