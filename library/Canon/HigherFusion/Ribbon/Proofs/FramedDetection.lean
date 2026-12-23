import Canon.HigherFusion.Ribbon.Proofs.AdjointDetection
import Canon.HigherFusion.Ribbon.Proofs.Currying
import Canon.HigherFusion.Ribbon.Proofs.FramedRestriction
import Canon.Lemmas.Bordism.Higher.Calculus

/-!
# Equivalences of diagrams on pictures are detected on framed pictures

A cell without gaps has no room for strands, so a picture into it is a simplex of parameters with
a simplex of rotations and nothing else: sending a cell to the cell without gaps of its dimension
is adjoint to the inclusion of these cells.  The elements of the pictures into a cell without gaps
are, up to the rotations, the framed pictures into it.  Hence a map of diagrams on pictures is
inverted by the coherent transformations into a diagram `G` of Kan complexes as soon as its
restriction to framed pictures, times the framed pictures into each cell without gaps, is inverted
by those into the restriction of `G`.

## Main definitions

* `HigherFusion.gapless n`: the cell without gaps over the `n`-simplex.
* `HigherFusion.emptyPicture`: the pictures without strands.

## Main results

* `HigherFusion.isWeakEquivalence_precomp_of_framed`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
open Canon (mapSpace)

noncomputable section

namespace HigherFusion

/-- The cell over the `n`-simplex with one interval in each direction. -/
def gapless (n : ℕ) : Cell :=
  ⟨n, fun _ ↦ 0, fun _ ↦ IntSimplex.const 0 n 0 1 zero_lt_one,
    fun _ j j' h ↦ absurd (Subsingleton.elim (α := Fin 1) j j') h.ne⟩

/-- A cell without gaps has no room for strands. -/
theorem notMem_tubeSpace_gapless {n : ℕ} (x : SpacePoint n) : x ∉ (gapless n).tubeSpace :=
  fun h ↦ h.2.1 ⟨0, (h.1 0).1.le, (h.1 0).2.le⟩

/-- The tube without strands over an operator on the parameters. -/
def emptyTube (J K : Cell) (p : Fin (J.dim + 1) →o Fin (K.dim + 1)) : TubeMap J K :=
  ⟨(p, ∅, 0), by
    refine ⟨isOpen_empty, Set.empty_subset _, fun _ _ ↦ rfl, fun _ h ↦ h.elim, ?_, fun _ h ↦ h.elim,
      fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim,
      fun _ _ _ ↦ ⟨∅, Set.empty_subset _, isCompact_empty, fun _ h ↦ h.elim⟩, fun _ _ _ _ _ _ ↦ ?_⟩
    · simp [contDiffOn_empty]
    · simp⟩

/-- The picture without strands over an operator on the parameters and given rotations. -/
def emptyPicture (J K : PictureCell) (p : Fin (J.cell.dim + 1) →o Fin (K.cell.dim + 1))
    (γ : C(ExtSimplex J.cell.dim, Matrix.rotationGroup 3)) : J ⟶ K :=
  ⟨(emptyTube J.cell K.cell p, γ, 0), fun _ _ _ ↦ rfl,
    continuousOn_const, fun _ h ↦ h.elim, fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩

/-- Pictures without strands with the same operator and rotations are equal. -/
theorem picture_ext_of_empty {J K : PictureCell} {f g : J ⟶ K} (hf : f.tube.U = ∅)
    (hg : g.tube.U = ∅) (hp : f.tube.param = g.tube.param) (hr : f.rot = g.rot) : f = g :=
  Picture.ext (TubeMap.ext hp (hf.trans hg.symm) (funext fun x ↦
    (f.tube.eq_zero x (by simp [hf])).trans (g.tube.eq_zero x (by simp [hg])).symm)) hr
    (funext fun x ↦ funext fun t ↦
      (f.frame_eq_zero x (by simp [hf]) t).trans (g.frame_eq_zero x (by simp [hg]) t).symm)

/-- A picture into a cell without gaps has no strands. -/
theorem U_eq_empty_of_gapless {J : PictureCell} {n : ℕ} (f : J ⟶ PictureCell.mk (gapless n)) :
    f.tube.U = ∅ :=
  Set.eq_empty_of_forall_notMem fun x hx ↦ notMem_tubeSpace_gapless _ (f.tube.mapsTo x hx)

/-- A picture through the picture without strands to the cell without gaps has no strands. -/
theorem U_comp_eq_empty {J K : PictureCell} (p : Fin (J.cell.dim + 1) →o Fin (K.cell.dim + 1))
    (γ : C(ExtSimplex J.cell.dim, Matrix.rotationGroup 3)) {L : PictureCell} (g : K ⟶ L) :
    (emptyPicture J K p γ ≫ g).tube.U = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx ↦ hx.1.elim

/-- The cells without gaps, as a category. -/
abbrev GaplessCell : Type :=
  InducedCategory PictureCellᵒᵖ fun n : ℕ ↦ op (PictureCell.mk (gapless n))

/-- Pictures into a cell without gaps are those out of the cell without gaps of the same
dimension. -/
def gaplessEquiv (n : GaplessCell) (J : PictureCellᵒᵖ) :
    ((inducedFunctor fun n : ℕ ↦ op (PictureCell.mk (gapless n))).obj n ⟶ J) ≃
      (n ⟶ (J.unop.cell.dim : GaplessCell)) where
  toFun f := InducedCategory.homMk
    (emptyPicture (PictureCell.mk (gapless J.unop.cell.dim)) (PictureCell.mk (gapless n))
      f.unop.tube.param f.unop.rot).op
  invFun g := (emptyPicture J.unop (PictureCell.mk (gapless J.unop.cell.dim)) OrderHom.id 1 ≫
    g.hom.unop).op
  left_inv f := by
    refine Quiver.Hom.unop_inj (picture_ext_of_empty (U_comp_eq_empty _ _ _)
      (U_eq_empty_of_gapless f.unop) (OrderHom.ext _ _ rfl) (ContinuousMap.ext fun s ↦ ?_))
    change f.unop.rot (ExtSimplex.map OrderHom.id s) * 1 = f.unop.rot s
    rw [mul_one, OrderHom.id_coe, ExtSimplex.map_id]
  right_inv g := by
    refine InducedCategory.hom_ext (Quiver.Hom.unop_inj (picture_ext_of_empty rfl
      (U_eq_empty_of_gapless g.hom.unop) (OrderHom.ext _ _ rfl) (ContinuousMap.ext fun s ↦ ?_)))
    change g.hom.unop.rot (ExtSimplex.map OrderHom.id s) * 1 = g.hom.unop.rot s
    rw [mul_one, OrderHom.id_coe, ExtSimplex.map_id]

/-- The identification is natural in the cell without gaps. -/
theorem gaplessEquiv_naturality (m n : GaplessCell) (J : PictureCellᵒᵖ) (f : m ⟶ n)
    (g : (inducedFunctor fun n : ℕ ↦ op (PictureCell.mk (gapless n))).obj n ⟶ J) :
    gaplessEquiv m J ((inducedFunctor fun n : ℕ ↦ op (PictureCell.mk (gapless n))).map f ≫ g) =
      f ≫ gaplessEquiv n J g :=
  InducedCategory.hom_ext (Quiver.Hom.unop_inj (picture_ext_of_empty rfl
    (U_comp_eq_empty _ _ _) rfl rfl))

/-- **Equivalences of diagrams on pictures are detected on framed pictures**: times the framed
pictures into the cells without gaps. -/
theorem isWeakEquivalence_precomp_of_framed {X Y G : PictureCellᵒᵖ ⥤ SSet.{0}} (m : X ⟶ Y)
    (hG : ∀ J, SSet.KanComplex (G.obj J))
    (h : ∀ n : ℕ, HigherCat.IsWeakEquivalence (coherentNat.precomp
      (Functor.whiskerLeft FramedPictureCell.incl.op m ▷
        discreteDiagram (coyoneda.obj (op (op (FramedPictureCell.mk (gapless n))))))
      (FramedPictureCell.incl.op ⋙ G))) :
    HigherCat.IsWeakEquivalence (coherentNat.precomp m G) := by
  have hR := Canon.InjectiveReplacement.isInjectivelyFibrant hG
  rw [Bridge.precomp_eq]
  refine (isWeakEquivalence_of_isIso _).comp (((Bridge.isWeakEquivalence_iff _).1 ?_).comp
    (isWeakEquivalence_of_isIso _))
  refine isWeakEquivalence_precomp_of_adjunction
    (Adjunction.adjunctionOfEquivRight gaplessEquiv gaplessEquiv_naturality) hR m fun n ↦ ?_
  let κ : coyoneda.obj (op (op (FramedPictureCell.mk (gapless n)))) ⟶
      FramedPictureCell.incl.op ⋙ coyoneda.obj (op (op (PictureCell.mk (gapless n)))) :=
    { app := fun J ↦ ↾fun q ↦ FramedPictureCell.incl.op.map q }
  have hκ : IsElementsEquivalence FramedPictureCell.incl.op κ :=
    { exists_iso := fun J r ↦ by
        obtain ⟨g, g', -, hg⟩ := Ribbon.exists_framed_factorisation
          (J := FramedPictureCell.mk J.unop.cell) (K := FramedPictureCell.mk (gapless n)) r.unop
        exact ⟨op (FramedPictureCell.mk J.unop.cell), g'.op, g.op, Quiver.Hom.unop_inj hg⟩
      exists_map := fun J₀ J₁ q q' g hg ↦ by
        have e := congrArg (fun f ↦ Picture.rot f.unop) hg
        have hrot : g.unop.rot = 1 := ContinuousMap.ext fun s ↦ by
          have e' : q.unop.1.rot (ExtSimplex.map g.unop.tube.param s) * g.unop.rot s =
              q'.unop.1.rot s := DFunLike.congr_fun e s
          rw [q.unop.2, q'.unop.2] at e'
          exact (one_mul _).symm.trans e'
        exact ⟨Quiver.Hom.op (show J₁.unop ⟶ J₀.unop from ⟨g.unop, hrot⟩), rfl,
          Quiver.Hom.unop_inj (Subtype.ext (congrArg Quiver.Hom.unop hg))⟩ }
  exact (isWeakEquivalence_precomp_discrete_iff hκ m _).2
    ((isWeakEquivalence_precomp_incl_iff _ hG).2 (h n))

end HigherFusion

end
