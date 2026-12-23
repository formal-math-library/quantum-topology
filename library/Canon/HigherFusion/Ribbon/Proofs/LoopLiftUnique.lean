import Canon.HigherFusion.Ribbon.Proofs.LiftProbe
import Canon.HigherFusion.Ribbon.Proofs.LoopAction
import Canon.HigherFusion.Ribbon.Proofs.LoopLiftFamily
import Canon.Lemmas.HigherFusion.Ribbon.SeparatedIntervals

/-!
# Lifts of loops are unique

A morphism into a level of the grid diagram is determined at the unit squares, and each of these
is read on a cell of one gap and one height over a point.  There a section on framed pictures
receives the restriction of a twisted one along any picture, so a lift of a loop is determined.
Lifts of all loops therefore compose along products and agree along homotopies: they form an
action.

## Main results

* `HigherFusion.hom_ext_unitSquares`: detection on the cells of one gap and one height.
* `HigherFusion.IsLoopLift.unique`: two lifts are equal.
* `HigherFusion.LoopAction.ofLifts`: the action of the lifts.
-/

open CategoryTheory MonoidalCategory Opposite HigherBord HigherCat

noncomputable section

namespace HigherFusion

variable (d : BoxCell) (r : Fin (BoxCell.toIndex.obj d 0).len)
  (s : Fin (BoxCell.toIndex.obj d 1).len) (t : Fin ((BoxCell.toIndex.obj d 2).len + 1))

/-- The indices of the intervals round a unit square. -/
def gapSquareIndex : ∀ i : Fin 3, Fin ((![1, 1, 0] : Fin 3 → ℕ) i + 1) →o Fin (d.cell.len i + 1)
  | 0 => pairHom (Fin.castSucc_le_succ r)
  | 1 => pairHom (Fin.castSucc_le_succ s)
  | 2 => OrderHom.const _ t

/-- It selects different intervals. -/
theorem gapSquareIndex_injective : ∀ i, Function.Injective (gapSquareIndex d r s t i)
  | 0 => fun a b h => by
    fin_cases a <;> fin_cases b <;>
      first
        | rfl
        | exact absurd h (Fin.castSucc_lt_succ (i := r)).ne
        | exact absurd h (Fin.castSucc_lt_succ (i := r)).ne'
  | 1 => fun a b h => by
    fin_cases a <;> fin_cases b <;>
      first
        | rfl
        | exact absurd h (Fin.castSucc_lt_succ (i := s)).ne
        | exact absurd h (Fin.castSucc_lt_succ (i := s)).ne'
  | 2 => fun a b _ => Subsingleton.elim (α := Fin 1) a b

/-- The cell round a unit square. -/
def squarePart : BoxCell :=
  ⟨d.cell.dim, ![1, 1, 0], fun i => (d.cell.I i).reindex (gapSquareIndex d r s t i), fun i =>
    IsSeparatedFamily.reindex (I := d.cell.I i) (fun _ _ h u => d.cell.separated i h u) _
      (gapSquareIndex_injective d r s t i)⟩

/-- Its operator. -/
def squarePartOperator : squarePart d r s t ⟶ d :=
  ⟨(OrderHom.id, fun i => gapSquareIndex d r s t i), fun i j u => by
    constructor
    · exact (congrArg ((d.cell.I i).a _) (ExtSimplex.map_id u)).le
    · exact (congrArg ((d.cell.I i).b _) (ExtSimplex.map_id u)).ge⟩

variable {E : Type} [SmallCategory E] [MonoidalCategory E] [BraidedCategory E] {θ : 𝟭 E ≅ 𝟭 E}

/-- Morphisms of grids that agree after every such operator agree. -/
theorem hom_ext_squarePart {z z' : (cellGroupoids E).obj (op d)} {f f' : z ⟶ z'}
    (h : ∀ r s t, ((cellGroupoids E).map (restrictOperator (squarePart d r s t).cell
        (OrderHom.const (Fin 1) (0 : Fin (d.cell.dim + 1))) ≫
          squarePartOperator d r s t).op).toFunctor.map f =
      ((cellGroupoids E).map (restrictOperator (squarePart d r s t).cell
        (OrderHom.const (Fin 1) (0 : Fin (d.cell.dim + 1))) ≫
          squarePartOperator d r s t).op).toFunctor.map f') :
    f = f' :=
  gridDiagram.hom_ext_gap fun r s t =>
    congrArg (gridDiagram.value (k := op (BoxCell.toIndex.obj
      ((squarePart d r s t).param (OrderHom.const (Fin 1) (0 : Fin (d.cell.dim + 1))))))
        (0 : Fin 1) (Fin.castSucc_le_succ (0 : Fin 1)) (Fin.castSucc_le_succ (0 : Fin 1))).map
      (h r s t)

open PseudoSection in
/-- **Morphisms of sections are determined on the cells of one gap and one height over a
point.** -/
theorem hom_ext_unitSquares {P : BoxCellᵒᵖ ⥤ Type} {φ ψ : PseudoSection P (cellGroupoids E)}
    {f f' : φ ⟶ ψ}
    (h : ∀ (c : BoxCell) (k : Fin (c.cell.dim + 1)), c.cell.len = ![1, 1, 0] →
      ∀ y : P.obj (op (c.param (OrderHom.const (Fin 1) k))), Hom.app f y = Hom.app f' y) :
    f = f' := by
  refine hom_ext_vertices fun {e} k x => ?_
  let d : BoxCell := e.param (OrderHom.const (Fin 1) k)
  refine hom_ext_squarePart d fun r s t => ?_
  let u : (squarePart d r s t).param (OrderHom.const (Fin 1) (0 : Fin 1)) ⟶ d :=
    restrictOperator (squarePart d r s t).cell (OrderHom.const (Fin 1) (0 : Fin 1)) ≫
      squarePartOperator d r s t
  have hy : Hom.app f (P.map u.op x) = Hom.app f' (P.map u.op x) :=
    h (squarePart d r s t) (0 : Fin 1) rfl _
  have n := f.naturality u.op x
  rw [hy] at n
  have := n.symm.trans (f'.naturality u.op x)
  rw [cancel_mono] at this
  exact this

variable {X : FramedPictureCell} {σ : PseudoSection (framedSet X) (cellGroupoids E)}
  {η : FramePath 0} {hη : η.rot = 1}
  {F F' : σ ⟶ (PseudoSection.precomp (framedLoopMap η hη X)).obj σ}

/-- Two lifts agree at a picture on a cell over a point where the probe exists. -/
theorem IsLoopLift.app_eq_of_probe (hF : IsLoopLift θ σ η hη F) (hF' : IsLoopLift θ σ η hη F')
    {c : BoxCell} (k : Fin (c.cell.dim + 1))
    (hc : HasCalculusAt (gridDelooping E) (c.param (OrderHom.const (Fin 1) k)))
    (hv : HasTwistedValues θ (c.param (OrderHom.const (Fin 1) k)))
    (y : (framedSet X).obj (op (c.param (OrderHom.const (Fin 1) k)))) :
    PseudoSection.Hom.app F y = PseudoSection.Hom.app F' y := by
  obtain ⟨ψ, ⟨β⟩⟩ := exists_liftProbe hc hv σ y
  let x := identityElement (c.param (OrderHom.const (Fin 1) k))
  have hy : (framedMap y.down.unop).app _ x = y :=
    ULift.ext _ _ (congrArg Quiver.Hom.op (Category.id_comp y.down.unop))
  have key := (hF y.down.unop ψ β k x).symm.trans (hF' y.down.unop ψ β k x)
  have := cellGroupoids.isGroupoid E (op (c.param (OrderHom.const (Fin 1) k)))
  have hx := Conjugate.eq key
  have := IsGroupoid.all_isIso (PseudoSection.Hom.app β x)
  exact hy ▸ (cancel_epi (PseudoSection.Hom.app β x)).1 hx

/-- **Lifts of a loop are unique.** -/
theorem IsLoopLift.unique
    (hc : ∀ J : BoxCell, J.cell.dim = 0 → J.cell.len = ![1, 1, 0] →
      HasCalculusAt (gridDelooping E) J)
    (hv : ∀ J : BoxCell, J.cell.dim = 0 → J.cell.len = ![1, 1, 0] → HasTwistedValues θ J)
    (hF : IsLoopLift θ σ η hη F) (hF' : IsLoopLift θ σ η hη F') : F = F' := by
  exact hom_ext_unitSquares fun c k hl y =>
    hF.app_eq_of_probe hF' k (hc _ rfl hl) (hv _ rfl hl) y

open PseudoSection in
/-- A lift of a product is componentwise the composite of lifts. -/
theorem IsLoopLift.mul_app
    (hc : ∀ J : BoxCell, J.cell.dim = 0 → J.cell.len = ![1, 1, 0] →
      HasCalculusAt (gridDelooping E) J)
    (hv : ∀ J : BoxCell, J.cell.dim = 0 → J.cell.len = ![1, 1, 0] → HasTwistedValues θ J)
    {p q : FramePath 0} {hp : p.rot = 1} {hq : q.rot = 1} {hpq : (p * q).rot = 1}
    {F : σ ⟶ (precomp (framedLoopMap p hp X)).obj σ}
    {G : σ ⟶ (precomp (framedLoopMap q hq X)).obj σ}
    {K : σ ⟶ (precomp (framedLoopMap (p * q) hpq X)).obj σ}
    (hF : IsLoopLift θ σ p hp F) (hG : IsLoopLift θ σ q hq G)
    (hK : IsLoopLift θ σ (p * q) hpq K) {d : BoxCellᵒᵖ} (x : (framedSet X).obj d) :
    Conjugate (Hom.app F x ≫ Hom.app G ((framedLoopMap p hp X).app _ x)) (Hom.app K x) := by
  have e := hK.unique hc hv (isLoopLift_mul hp hq hpq hF hG)
  subst e
  exact (Conjugate.refl (Hom.app F x)).comp
    (Conjugate.comp_id _ (eqToHom_app_conjugate (precomp_framedLoopMap_mul hp hq hpq) _)).symm

open PseudoSection in
/-- Lifts at the ends of a family differ by its morphism. -/
theorem IsLoopLift.family_app
    (hc : ∀ J : BoxCell, J.cell.dim = 0 → J.cell.len = ![1, 1, 0] →
      HasCalculusAt (gridDelooping E) J)
    (hv : ∀ J : BoxCell, J.cell.dim = 0 → J.cell.len = ![1, 1, 0] → HasTwistedValues θ J)
    (H : FramePath 1) (hH : H.rot = 1)
    {F : σ ⟶ (precomp (framedLoopMap (H.comap (OrderHom.const (Fin 1) (0 : Fin 2)))
      (FramePath.comap_rot hH _) X)).obj σ}
    {K : σ ⟶ (precomp (framedLoopMap (H.comap (OrderHom.const (Fin 1) (1 : Fin 2)))
      (FramePath.comap_rot hH _) X)).obj σ}
    (hF : IsLoopLift θ σ _ (FramePath.comap_rot hH _) F)
    (hK : IsLoopLift θ σ _ (FramePath.comap_rot hH _) K) {e : BoxCell}
    (k : Fin (e.cell.dim + 1)) (x : (framedSet X).obj (op (e.param (OrderHom.const (Fin 1) k)))) :
    Conjugate (Hom.app F x ≫ σ.homotopyApp H hH k x) (Hom.app K x) := by
  have e := hK.unique hc hv (isLoopLift_family H hH hF)
  subst e
  exact (Conjugate.refl (Hom.app F x)).comp
    (Conjugate.of_eq (σ.homotopyHom_app H hH k x).symm)

open PseudoSection in
/-- **Lifts of all loops act.** -/
def LoopAction.ofLifts
    (hc : ∀ J : BoxCell, J.cell.dim = 0 → J.cell.len = ![1, 1, 0] →
      HasCalculusAt (gridDelooping E) J)
    (hv : ∀ J : BoxCell, J.cell.dim = 0 → J.cell.len = ![1, 1, 0] → HasTwistedValues θ J)
    (h : ∀ η : FramePath 0, HasLoopLift θ σ η) : LoopAction σ where
  app η hη := (h η hη).choose
  mul p q hp hq hpq _ _ x :=
    IsLoopLift.mul_app hc hv (h p hp).choose_spec (h q hq).choose_spec
      (h (p * q) hpq).choose_spec x
  family H hH _ k x :=
    IsLoopLift.family_app hc hv H hH (h _ (FramePath.comap_rot hH _)).choose_spec
      (h _ (FramePath.comap_rot hH _)).choose_spec k x

/-- Its morphisms are lifts. -/
theorem LoopAction.isLoopLift_ofLifts
    (hc : ∀ J : BoxCell, J.cell.dim = 0 → J.cell.len = ![1, 1, 0] →
      HasCalculusAt (gridDelooping E) J)
    (hv : ∀ J : BoxCell, J.cell.dim = 0 → J.cell.len = ![1, 1, 0] → HasTwistedValues θ J)
    (h : ∀ η : FramePath 0, HasLoopLift θ σ η) (η : FramePath 0) (hη : η.rot = 1) :
    IsLoopLift θ σ η hη ((LoopAction.ofLifts hc hv h).app η hη) :=
  (h η hη).choose_spec

end HigherFusion

end
