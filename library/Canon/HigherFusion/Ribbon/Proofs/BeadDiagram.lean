import Canon.HigherFusion.Ribbon.Proofs.BeadSpace
import Canon.Lemmas.HigherFusion.Ribbon.FramedDiagram

/-!
# Families of tangles with beads on the operators of cells

An operator of cells keeps the colours and the heights on the part of a tangle with beads in the
boxes of its source, whose intervals lie in those of its target.  So the families of tangles with
beads over the parameters form a diagram on the operators over that of framed tangles.

## Main definitions

* `HigherFusion.beadTangleDiagram`: the diagram.
-/

open CategoryTheory Simplicial Opposite HigherBord Set

noncomputable section

namespace HigherFusion

variable {S : Type} {c : ℕ} {J K : Cell} {p q n : ℕ}

/-- The part of a tangle with beads in the boxes of the source of an operator. -/
def BeadTangleSimplex.pull (e : CellOperator J K) (θ : Fin (p + 1) →o Fin (J.dim + 1))
    (σ : BeadTangleSimplex S c K p) (hσ : σ.param = e.tube.param.comp θ) :
    BeadTangleSimplex S c J p where
  toFramedTangleSimplex := σ.toFramedTangleSimplex.pull e θ hσ
  rot_eq := σ.rot_eq
  colour := colourOn (σ.toTangleSimplex.pull e θ hσ).points σ.colour
  height := (σ.toTangleSimplex.pull e θ hσ).points.indicator σ.height
  isBead := by
    have hI : σ.tangle.I = fun i => (K.I i).spatial (e.tube.param.comp θ) :=
      σ.tangle_I.trans (by rw [hσ])
    refine σ.isBead.mono (σ.toTangleSimplex.points_pull_subset e θ hσ)
      (fun x hx => e.pullback_normal_tube θ σ.tangle hI hx) fun x _ => ?_
    rintro ⟨i, j, h⟩
    refine ⟨i, e.1.2 i j, ?_⟩
    have he := e.2 i j (ExtSimplex.map θ x.2)
    rw [hI]
    change (K.I i).a (e.1.2 i j) (ExtSimplex.map (e.1.1.comp θ) x.2) ≤ x.1 i ∧
      x.1 i ≤ (K.I i).b (e.1.2 i j) (ExtSimplex.map (e.1.1.comp θ) x.2)
    rw [OrderHom.comp_coe, ExtSimplex.map_comp]
    exact ⟨he.1.trans h.1, h.2.trans he.2⟩

/-- The part in a smaller box depends only on the tangle with beads. -/
theorem BeadTangleSimplex.pull_congr (e : CellOperator J K) (θ : Fin (p + 1) →o Fin (J.dim + 1))
    {σ τ : BeadTangleSimplex S c K p} (h : σ = τ) (hσ : σ.param = e.tube.param.comp θ) :
    σ.pull e θ hσ = τ.pull e θ (h ▸ hσ) := by
  subst h
  rfl

/-- The parts of tangles with beads in smaller boxes restrict. -/
theorem BeadTangleSimplex.restrict_pull (α : Fin (q + 1) →o Fin (p + 1)) (e : CellOperator J K)
    (θ : Fin (p + 1) →o Fin (J.dim + 1)) (σ : BeadTangleSimplex S c K p)
    (hσ : σ.param = e.tube.param.comp θ) :
    (σ.pull e θ hσ).restrict α = (σ.restrict α).pull e (θ.comp α)
      ((congrArg (fun β => OrderHom.comp β α) hσ).trans rfl) := by
  have h := congrArg TangleSimplex.points (TangleSimplex.restrict_pull α e θ σ.toTangleSimplex hσ)
  exact ext' (FramedTangleSimplex.restrict_pull α e θ σ.toFramedTangleSimplex hσ)
    ((colourOn_comp (overParam α) _ σ.colour).symm.trans
      (congrArg (fun M => colourOn M (σ.colour ∘ overParam α)) h))
    (Eq.trans (funext fun x => (indicator_comp_right (overParam α) (g := σ.height)).symm)
      (congrArg (fun M => M.indicator (σ.height ∘ overParam α)) h))

/-- The framed tangles of a family of tangles with beads. -/
abbrev beadFamilyForget (σ : SectionFamily (beadTangleProj S c J) n) :
    SectionFamily (framedTangleProj J) n :=
  ⟨fun p θ η => (σ.1 p θ η).toFramedTangleSimplex, σ.2.1, fun p q α θ η =>
    congrArg BeadTangleSimplex.toFramedTangleSimplex (σ.2.2 p q α θ η)⟩

/-- Families of tangles with beads pulled back along an operator. -/
def beadFamilyPull (e : CellOperator J K) (σ : SectionFamily (beadTangleProj S c K) n) :
    SectionFamily (beadTangleProj S c J) n :=
  ⟨fun p θ η => (σ.1 p (e.tube.param.comp θ) η).pull e θ ((beadFamilyForget σ).param_eq p _ η),
    fun _ _ _ => rfl, fun p q α θ η => by
      refine (BeadTangleSimplex.restrict_pull α e θ _ _).trans ?_
      exact BeadTangleSimplex.pull_congr e _ (σ.2.2 p q α _ η) _⟩

variable (S c) in
/-- The families of tangles with beads over the parameters, on the operators of cells. -/
def beadTangleDiagram : BoxCellᵒᵖ ⥤ SSet.{0} where
  obj J := sectionFamilies (beadTangleProj S c J.unop.cell)
  map f :=
    { app := fun _ => TypeCat.ofHom (beadFamilyPull f.unop)
      naturality := fun _ _ _ => rfl }
  map_id J := by
    ext L σ : 4
    refine SectionFamily.ext' fun p θ η => ?_
    change SectionFamily (beadTangleProj S c J.unop.cell) L.unop.len at σ
    let s := σ.1 p θ η
    let e : CellOperator J.unop.cell J.unop.cell := 𝟙 J.unop
    have hs : s.param = θ := (beadFamilyForget σ).param_eq p θ η
    have h : s.toFramedTangleSimplex.pull e θ hs = s.toFramedTangleSimplex :=
      congrArg (fun τ : SectionFamily (framedTangleProj J.unop.cell) L.unop.len => τ.1 p θ η)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (framedTangleDiagram.map_id J) L)
          (beadFamilyForget σ : (framedTangleDiagram.obj J).obj L) :)
    have hM : (s.toTangleSimplex.pull e θ hs).points = s.toTangleSimplex.points :=
      congrArg (fun a : FramedTangleSimplex J.unop.cell p => a.toTangleSimplex.points) h
    exact BeadTangleSimplex.ext' h
      ((congrArg (fun M => colourOn M s.colour) hM).trans s.isBead.colourOn_self)
      ((congrArg (fun M => M.indicator s.height) hM).trans s.isBead.indicator_height)
  map_comp {J K N} f g := by
    ext L σ : 4
    refine SectionFamily.ext' fun p θ η => ?_
    change SectionFamily (beadTangleProj S c J.unop.cell) L.unop.len at σ
    let e : CellOperator N.unop.cell K.unop.cell := g.unop
    let e' : CellOperator K.unop.cell J.unop.cell := f.unop
    let d : CellOperator N.unop.cell J.unop.cell := g.unop ≫ f.unop
    let s := σ.1 p (d.tube.param.comp θ) η
    have hs : s.param = d.tube.param.comp θ := (beadFamilyForget σ).param_eq p _ η
    have h : s.toFramedTangleSimplex.pull d θ hs =
        (s.toFramedTangleSimplex.pull e' (e.tube.param.comp θ) hs).pull e θ rfl :=
      congrArg (fun τ : SectionFamily (framedTangleProj N.unop.cell) L.unop.len => τ.1 p θ η)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (framedTangleDiagram.map_comp f g) L)
          (beadFamilyForget σ : (framedTangleDiagram.obj J).obj L) :)
    let B := ((s.toTangleSimplex.pull e' (e.tube.param.comp θ) hs).pull e θ rfl).points
    have hM : (s.toTangleSimplex.pull d θ hs).points = B :=
      congrArg (fun a : FramedTangleSimplex N.unop.cell p => a.toTangleSimplex.points) h
    have hB : B ⊆ (s.toTangleSimplex.pull e' (e.tube.param.comp θ) hs).points :=
      TangleSimplex.points_pull_subset e θ _ rfl
    exact BeadTangleSimplex.ext' h
      ((congrArg (fun M => colourOn M s.colour) hM).trans (colourOn_colourOn hB s.colour).symm)
      ((congrArg (fun M => M.indicator s.height) hM).trans
        ((indicator_indicator _ _ _).trans
          (congrArg (fun M => M.indicator s.height) (inter_eq_left.2 hB))).symm)

end HigherFusion

end
