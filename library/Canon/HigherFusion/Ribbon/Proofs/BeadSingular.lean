import Canon.HigherFusion.Ribbon.Proofs.BeadDiagram
import Canon.HigherFusion.Ribbon.Proofs.BeadPictureEquivalence
import Canon.HigherFusion.Ribbon.Proofs.PictureEquivalence

/-!
# Natural families of framed pictures into standard cells and tangles with beads

An operator into a cell factors through the restriction of the cell along its parameters, so the
natural families of values of a presheaf of sets on the operators are the compatible families of
values at the restricted cells.  For the framed pictures into a standard cell these are families
of pictures over the parameters, whose tangles with beads form a natural map to the diagram of
tangles with beads, a weak equivalence at each cell.

## Main definitions

* `HigherFusion.framedStandardPictures len`: framed pictures into the standard cell, on boxes.
* `HigherFusion.singularToBeadTangles len`: the map to tangles with beads.

## Main results

* `HigherFusion.SingularSimplex.ext_restrictOperator`,
  `HigherFusion.exists_singularSimplex_restrictOperator`: natural families at restricted cells.
* `HigherFusion.IntoSimplex.beadTangle_pull`: tangles with beads of parts of pictures.
* `HigherFusion.isWeakEquivalence_singularToBeadTangles_app`
-/

open CategoryTheory Simplicial Opposite HigherBord Set

noncomputable section

namespace HigherFusion

section Restricted

variable {G : BoxCellᵒᵖ ⥤ Type} {J : BoxCellᵒᵖ} {n : SimplexCategoryᵒᵖ}

/-- A natural family is determined by its values at the restricted cells. -/
theorem SingularSimplex.ext_restrictOperator
    {σ τ : SingularSimplex boxParam (G ⋙ SimplicialObject.const Type) J n}
    (h : ∀ p (θ : Fin (p + 1) →o Fin (J.unop.cell.dim + 1))
        (η : Fin (p + 1) →o Fin (n.unop.len + 1)),
      σ.app (restrictOperator J.unop.cell θ).op (SimplexCategory.Hom.mk η) =
        τ.app (restrictOperator J.unop.cell θ).op (SimplexCategory.Hom.mk η)) : σ = τ := by
  refine SingularSimplex.ext' fun K f q => ?_
  let d := operatorFactor f.unop f.unop.1.1 rfl
  have hf : (restrictOperator J.unop.cell f.unop.1.1).op ≫ d.op = f :=
    Quiver.Hom.unop_inj (Subtype.ext (Prod.ext rfl rfl))
  have key : ∀ ρ : SingularSimplex boxParam (G ⋙ SimplicialObject.const Type) J n,
      ρ.app f q = G.map d.op (ρ.app (restrictOperator J.unop.cell f.unop.1.1).op
        (SimplexCategory.Hom.mk q.toOrderHom)) := fun ρ => by
    have h' := ρ.naturality d.op (restrictOperator J.unop.cell f.unop.1.1).op
      (SimplexCategory.Hom.mk q.toOrderHom)
    rw [hf] at h'
    exact (congrArg (ρ.app f) (Category.id_comp q)).symm.trans h'
  exact (key σ).trans ((congrArg (G.map d.op) (h _ f.unop.1.1 q.toOrderHom)).trans (key τ).symm)

/-- Compatible values at the restricted cells come from a natural family. -/
theorem exists_singularSimplex_restrictOperator
    (v : ∀ p (θ : Fin (p + 1) →o Fin (J.unop.cell.dim + 1)),
      (Fin (p + 1) →o Fin (n.unop.len + 1)) →
        G.obj (op (show BoxCell from J.unop.cell.restrictParam θ)))
    (hv : ∀ p q (α : Fin (q + 1) →o Fin (p + 1)) θ η,
      G.map (restrictStep θ α).op (v p θ η) = v q (θ.comp α) (η.comp α)) :
    ∃ σ : SingularSimplex boxParam (G ⋙ SimplicialObject.const Type) J n, ∀ p θ η,
      σ.app (restrictOperator J.unop.cell θ).op (SimplexCategory.Hom.mk η) = v p θ η := by
  refine ⟨{
    app := fun {K} f q => G.map (operatorFactor f.unop f.unop.1.1 rfl).op
      (v K.unop.cell.dim f.unop.1.1 q.toOrderHom)
    naturality := fun {K L} g f q => ?_ }, fun p θ η => ?_⟩
  · have he : (restrictStep f.unop.1.1 g.unop.1.1).op ≫
        (operatorFactor (g.unop ≫ f.unop) (f.unop.1.1.comp g.unop.1.1) rfl).op =
          (operatorFactor f.unop f.unop.1.1 rfl).op ≫ g :=
      Quiver.Hom.unop_inj (Subtype.ext (Prod.ext rfl rfl))
    exact (congrArg (G.map (operatorFactor (g.unop ≫ f.unop) (f.unop.1.1.comp g.unop.1.1) rfl).op)
      (hv _ _ g.unop.1.1 f.unop.1.1 q.toOrderHom).symm).trans
        (((G.map_comp_apply _ _ _).symm.trans (congrArg
          (fun e => G.map e (v K.unop.cell.dim f.unop.1.1 q.toOrderHom)) he)).trans
            (G.map_comp_apply _ _ _))
  · have e : operatorFactor (restrictOperator J.unop.cell θ) θ rfl = 𝟙 _ :=
      Subtype.ext (Prod.ext rfl rfl)
    exact (congrArg (fun e => G.map (Quiver.Hom.op e) (v p θ η)) e).trans (G.map_id_apply _ _)

end Restricted

variable (len : Fin 3 → ℕ)

/-- The framed pictures into the standard cell with the numbers `len` of gaps, on boxes, as
sets. -/
abbrev standardPictureSets : BoxCellᵒᵖ ⥤ Type :=
  BoxCell.toFramed.op ⋙ yoneda.obj (FramedPictureCell.mk (Cell.standard len))

/-- The framed pictures into a standard cell, on boxes. -/
abbrev framedStandardPictures : BoxCellᵒᵖ ⥤ SSet.{0} :=
  standardPictureSets len ⋙ SimplicialObject.const Type

variable {len}

/-- A framed picture from a restricted cell, over its parameters. -/
def IntoSimplex.ofFramed {J : Cell} {p : ℕ} (θ : Fin (p + 1) →o Fin (J.dim + 1))
    (P : (standardPictureSets len).obj (op (show BoxCell from J.restrictParam θ))) :
    IntoSimplex len J p :=
  ⟨θ, P.1, P.2⟩

/-- The tangle with beads of the part of a picture in a smaller box. -/
theorem IntoSimplex.beadTangle_pull {J K : BoxCellᵒᵖ} (g : J ⟶ K) {p : ℕ}
    (θ : Fin (p + 1) →o Fin (K.unop.cell.dim + 1))
    (P : (standardPictureSets len).obj
      (op (show BoxCell from J.unop.cell.restrictParam (g.unop.1.1.comp θ)))) :
    (IntoSimplex.ofFramed θ ((standardPictureSets len).map (operatorFactor
        (restrictOperator K.unop.cell θ ≫ g.unop) (g.unop.1.1.comp θ) rfl).op P)).beadTangle =
      (IntoSimplex.ofFramed (g.unop.1.1.comp θ) P).beadTangle.pull g.unop θ rfl := by
  set d := operatorFactor (restrictOperator K.unop.cell θ ≫ g.unop) (g.unop.1.1.comp θ) rfl
  let a : IntoSimplex len J.unop.cell p := IntoSimplex.ofFramed (g.unop.1.1.comp θ) P
  let b : IntoSimplex len K.unop.cell p :=
    IntoSimplex.ofFramed θ ((standardPictureSets len).map d.op P)
  change b.beadTangle = a.beadTangle.pull g.unop θ rfl
  have hfold : b.fold.framedTangle = a.fold.framedTangle.pull g.unop θ rfl :=
    (congrArg (fun Q => (⟨θ, Q⟩ : PictureSimplex K.unop.cell p).framedTangle)
      (Category.assoc _ _ _)).trans
        (PictureSimplex.framedTangle_pull g.unop θ (P.1 ≫ foldPicture len))
  have hf : b.beadTangle.toFramedTangleSimplex =
      a.beadTangle.toFramedTangleSimplex.pull g.unop θ rfl :=
    b.beadTangle_toFramedTangleSimplex.trans (hfold.trans
      (FramedTangleSimplex.pull_congr g.unop θ a.beadTangle_toFramedTangleSimplex rfl).symm)
  have hpts : b.beadTangle.toTangleSimplex.points =
      (a.beadTangle.toTangleSimplex.pull g.unop θ rfl).points :=
    congrArg (fun s : FramedTangleSimplex K.unop.cell p => s.toTangleSimplex.points) hf
  have hB : b.fold.tangle.points = b.beadTangle.toTangleSimplex.points :=
    congrArg (fun s : FramedTangleSimplex K.unop.cell p => s.toTangleSimplex.points)
      b.beadTangle_toFramedTangleSimplex.symm
  have hA : a.fold.tangle.points = a.beadTangle.toTangleSimplex.points :=
    congrArg (fun s : FramedTangleSimplex J.unop.cell p => s.toTangleSimplex.points)
      a.beadTangle_toFramedTangleSimplex.symm
  let D : TubeMap (K.unop.cell.restrictParam θ)
      (J.unop.cell.restrictParam (g.unop.1.1.comp θ)) := (BoxCell.toPicture.map d).tube
  have htarget : ∀ {x : SpacePoint p}, x ∈ D.U → D.toTarget x = x := fun {x} hx =>
    Prod.ext (indicator_of_mem hx _) (ExtSimplex.map_id x.2)
  have hval : ∀ x ∈ (a.beadTangle.toTangleSimplex.pull g.unop θ rfl).points,
      x ∈ a.fold.tangle.points ∧ x ∈ b.picture.tube.U ∧ x ∈ a.picture.tube.U ∧
        b.picture.tube.ψ x = a.picture.tube.ψ x := fun x hx => by
    have hxb : x ∈ b.fold.tangle.points := by rwa [hB, hpts]
    have hbU : x ∈ b.picture.tube.U :=
      (Set.ext_iff.1 b.fold_U x).1 (b.fold.mem_tangle.1 hxb).1
    exact ⟨hA ▸ TangleSimplex.points_pull_subset g.unop θ _ rfl hx, hbU,
      (congrArg (· ∈ a.picture.tube.U) (htarget hbU.1)).mp hbU.2,
      (TubeMap.compMap_of_mem _ _ hbU).trans (congrArg a.picture.tube.ψ (htarget hbU.1))⟩
  refine BeadTangleSimplex.ext' hf ?_ ?_
  · rw [b.beadTangle_colour, hB, hpts]
    change colourOn _ b.colour = colourOn _ a.beadTangle.colour
    funext x
    by_cases hx : x ∈ (a.beadTangle.toTangleSimplex.pull g.unop θ rfl).points
    · obtain ⟨hxa, hbU, haU, hψ⟩ := hval x hx
      rw [colourOn_of_mem _ hx, colourOn_of_mem _ hx, a.beadTangle_colour,
        colourOn_of_mem _ hxa]
      exact (colourOn_of_mem _ hbU).trans ((congrArg gapColour hψ).trans
        (colourOn_of_mem (fun x => gapColour (a.picture.tube.ψ x)) haU).symm)
    · rw [colourOn_of_notMem _ hx, colourOn_of_notMem _ hx]
  · rw [b.beadTangle_height, hB, hpts]
    change Set.indicator _ b.height = Set.indicator _ a.beadTangle.height
    funext x
    by_cases hx : x ∈ (a.beadTangle.toTangleSimplex.pull g.unop θ rfl).points
    · obtain ⟨hxa, hbU, haU, hψ⟩ := hval x hx
      rw [indicator_of_mem hx, indicator_of_mem hx, a.beadTangle_height, indicator_of_mem hxa]
      exact (indicator_of_mem hbU _).trans
        ((congrArg (fun u : Fin 3 → ℝ => u 2 / 4 + 1 / 2) hψ).trans
          (indicator_of_mem haU fun x => a.picture.tube.ψ x 2 / 4 + 1 / 2).symm)
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]

/-- The pictures of a natural family over the restricted cells. -/
def intoFamilyOfSingular {J : BoxCellᵒᵖ} {n : SimplexCategoryᵒᵖ}
    (σ : SingularSimplex boxParam (framedStandardPictures len) J n) :
    SectionFamily (intoProj J.unop.cell len) n.unop.len :=
  ⟨fun _ θ η => IntoSimplex.ofFramed θ
      (σ.app (restrictOperator J.unop.cell θ).op (SimplexCategory.Hom.mk η)),
    fun _ _ _ => rfl, fun _ _ α θ η => congrArg (IntoSimplex.ofFramed (θ.comp α))
      (σ.naturality (restrictStep θ α).op
        (restrictOperator J.unop.cell θ).op (SimplexCategory.Hom.mk η)).symm⟩

variable (len)

/-- Natural families of framed pictures into a standard cell as sections over the parameters. -/
def singularToIntoSections (J : BoxCellᵒᵖ) :
    singularObj boxParam (framedStandardPictures len) J ⟶
      sectionFamilies (intoProj J.unop.cell len) where
  app _ := TypeCat.ofHom intoFamilyOfSingular
  naturality _ _ _ := rfl

/-- Natural families of framed pictures are the sections over the parameters. -/
theorem isIso_singularToIntoSections (J : BoxCellᵒᵖ) : IsIso (singularToIntoSections len J) := by
  have hinj : ∀ {p : ℕ} {θ : Fin (p + 1) →o Fin (J.unop.cell.dim + 1)}
      {P Q : (standardPictureSets len).obj (op (show BoxCell from J.unop.cell.restrictParam θ))},
      IntoSimplex.ofFramed θ P = IntoSimplex.ofFramed θ Q → P = Q := fun h =>
    Subtype.ext (eq_of_heq (IntoSimplex.mk.inj h).2)
  have : ∀ n, IsIso ((singularToIntoSections len J).app n) := fun n => by
    refine (isIso_iff_bijective _).2 ⟨fun σ σ' h => ?_, fun τ => ?_⟩
    · exact SingularSimplex.ext_restrictOperator fun p θ η => hinj
        (congrArg (fun s : SectionFamily (intoProj J.unop.cell len) n.unop.len => s.1 p θ η) h)
    · change SectionFamily (intoProj J.unop.cell len) n.unop.len at τ
      have hex : ∀ p θ η, ∃ P : (standardPictureSets len).obj
          (op (show BoxCell from J.unop.cell.restrictParam θ)),
          IntoSimplex.ofFramed θ P = τ.1 p θ η := fun p θ η => by
        have h : (τ.1 p θ η).param = θ := congrArg SimplexCategory.Hom.toOrderHom
          (SSet.stdSimplex.objEquiv.symm.injective (τ.2.1 p θ η))
        generalize τ.1 p θ η = s at h
        subst h
        exact ⟨⟨s.picture, s.rot_eq⟩, rfl⟩
      choose v hv using hex
      obtain ⟨σ, hσ⟩ := exists_singularSimplex_restrictOperator v fun p q α θ η => hinj
        ((congrArg (IntoSimplex.restrict α) (hv p θ η)).trans
          ((τ.2.2 p q α θ η).trans (hv q (θ.comp α) (η.comp α)).symm))
      exact ⟨σ, SectionFamily.ext' fun p θ η =>
        (congrArg (IntoSimplex.ofFramed θ) (hσ p θ η)).trans (hv p θ η)⟩
  exact NatIso.isIso_of_isIso_app _

/-- The tangles with beads of natural families of framed pictures into a standard cell. -/
def singularToBeadTangles : singularPresheaf boxParam (framedStandardPictures len) ⟶
    beadTangleDiagram (GapColour len) (len 2) where
  app J := singularToIntoSections len J ≫ sectionMap (intoBeadTangle J.unop.cell len) rfl
  naturality {J K} g := by
    ext n σ : 4
    refine SectionFamily.ext' fun p θ η => ?_
    let d := operatorFactor (restrictOperator K.unop.cell θ ≫ g.unop) (g.unop.1.1.comp θ) rfl
    have hf : (restrictOperator J.unop.cell (g.unop.1.1.comp θ)).op ≫ d.op =
        g ≫ (restrictOperator K.unop.cell θ).op :=
      Quiver.Hom.unop_inj (Subtype.ext (Prod.ext rfl rfl))
    have h := (congrArg (fun f : J ⟶ op (show BoxCell from K.unop.cell.restrictParam θ) =>
      SingularSimplex.app σ f (SimplexCategory.Hom.mk η)) hf).symm.trans
      (SingularSimplex.naturality σ d.op
        (restrictOperator J.unop.cell (g.unop.1.1.comp θ)).op (SimplexCategory.Hom.mk η))
    exact (congrArg (fun Q => (IntoSimplex.ofFramed (len := len) θ Q).beadTangle) h).trans
      (IntoSimplex.beadTangle_pull g θ _)

/-- **Natural families of framed pictures into a standard cell are tangles with beads up to weak
equivalence.** -/
theorem isWeakEquivalence_singularToBeadTangles_app (J : BoxCellᵒᵖ) :
    HigherCat.IsWeakEquivalence ((singularToBeadTangles len).app J) := by
  have := isIso_singularToIntoSections len J
  exact (HigherCat.isWeakEquivalence_of_isIso (singularToIntoSections len J)).comp
    (isFibreHomotopyEquivalence_intoBeadTangle J.unop.cell len).isWeakEquivalence_sectionMap

end HigherFusion

end
