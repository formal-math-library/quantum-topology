import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.FoldArrows
import Canon.CobordismGeneral.Values.Proofs.Reversed.FibreClasses
import Canon.Lemmas.CobordismGeneral.Bicategory.ReversedAdjunction
import Canon.CobordismGeneral.Values.Proofs.Exchange.Cuts

/-!
# Adjoint cells of the plane

The composite of 1-morphisms of the fibres over two consecutive edges has as cell the pasting of
their cells.  So being given by an adjunction in the fibre over an edge is a relation between
opposite cells of the plane which is kept by composition in both directions, and the adjoints of
the unit and the counit of an adjunction are the counit and the unit of the reversed one.

## Main results

* `CobordismGeneral.Values.fibreClass_compObj`: composites in the fibres go to pastings.
* `CobordismGeneral.Values.IsRightAdjointCell`, `isRightAdjointCell_horCell`: horizontal composites
  of adjoint cells.
* `CobordismGeneral.Values.exists_reversed_adjunction`: the reversed adjunction.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge
  CobordismLow.DimensionTwo.DualPart CobordismLow.DualLink CobordismGeneral.Exchange
open scoped Bicategory

noncomputable section

namespace CobordismGeneral.Values

variable {W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{0}))}
  (hW : IsTripleSegal W)

/-- Identifications of the ends do not change the arrow. -/
theorem arrow_eqToIso_conj {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
    {p q p' q' : HoPoint hZ} (hp : p' = p) (hq : q' = q) (f : p ⟶ q) :
    HoPoint.arrow ((eqToIso hp).hom ≫ f ≫ (eqToIso hq).inv) = HoPoint.arrow f :=
  HoPoint.arrow_congr hp f hq.symm

/-- An edge of the pinned plane, in the homotopy category. -/
abbrev edgePoint (t : levelPoint (pinned (plane W)) 1) :
    HoPoint ((isMarked_plane hW).isPinned.segal 1) :=
  ⟨t⟩

/-- The edges of the named sides of a triangle. -/
theorem mkOfLe_sides :
    SimplexCategory.mkOfLe (0 : Fin (1 + 1 + 1)) (0 ⊔ 1) le_sup_left =
        SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) ∧
      SimplexCategory.mkOfLe (1 : Fin (1 + 1 + 1)) (1 ⊔ 2) le_sup_left =
        SimplexCategory.subinterval (n := 1 + 1) 1 1 le_rfl ∧
      SimplexCategory.mkOfLe (0 : Fin (1 + 1 + 1)) (0 ⊔ 2) le_sup_left =
        SimplexCategory.mkOfLe (n := 2) 0 2 (by decide) := by
  decide

/-- The first side of a triangle as a face. -/
theorem subinterval_fst :
    SimplexCategory.subinterval (n := 1 + 1) 0 1 (by omega) = SimplexCategory.δ (2 : Fin 3) := by
  decide

/-- The long side of a triangle as a face. -/
theorem mkOfLe_long :
    SimplexCategory.mkOfLe (n := 2) 0 2 (by decide) = SimplexCategory.δ (1 : Fin 3) := by
  decide

section Paste

variable {x y z : Objects W}
  {a a' : FibreBicat hW (edgeShape x y)} {b b' : FibreBicat hW (edgeShape y z)}
  {d d' : FibreBicat hW (edgeShape x z)}
  (w : CompObj (isSegalFamily_chainFibre hW) (pairShape hW x y z) a b d)
  (w' : CompObj (isSegalFamily_chainFibre hW) (pairShape hW x y z) a' b' d')

/-- The point of an object of pairs. -/
abbrev pairPoint : levelPoint (pinned (plane W)) 2 :=
  sectionPoint (pairShape hW x y z).shape w.pair.mark

/-- Its first side is that of the first factor. -/
theorem edgeOf_pairPoint_fst :
    edgeOf (pinned (plane W)) (pairPoint hW w) 0 1 = sectionPoint (edgeShape x y) a.mark :=
  (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ (pairPoint hW w)) mkOfLe_sides.1).trans
    ((levelMap_sectionPoint (pairShape hW x y z).fstMap w.pair.mark).trans
      (congrArg (fun o : FibreBicat hW (edgeShape x y) => sectionPoint _ o.mark) w.fst_eq))

/-- Its second side is that of the second factor. -/
theorem edgeOf_pairPoint_snd :
    edgeOf (pinned (plane W)) (pairPoint hW w) 1 2 = sectionPoint (edgeShape y z) b.mark :=
  (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ (pairPoint hW w)) mkOfLe_sides.2.1).trans
    ((levelMap_sectionPoint (pairShape hW x y z).sndMap w.pair.mark).trans
      (congrArg (fun o : FibreBicat hW (edgeShape y z) => sectionPoint _ o.mark) w.snd_eq))

/-- Its long side is that of the composite. -/
theorem edgeOf_pairPoint_comp :
    edgeOf (pinned (plane W)) (pairPoint hW w) 0 2 = sectionPoint (edgeShape x z) d.mark :=
  (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => levelMap θ (pairPoint hW w)) mkOfLe_sides.2.2).trans
    ((levelMap_sectionPoint (pairShape hW x y z).compMap w.pair.mark).trans
      (congrArg (fun o : FibreBicat hW (edgeShape x z) => sectionPoint _ o.mark) w.comp_eq))

variable {hW}

/-- The first side, as an object of the homotopy category. -/
abbrev pairFstIso :
    edgePoint hW (edgeOf (pinned (plane W)) (pairPoint hW w) 0 1) ≅
      sectionHo (c := edgeShape x y) hW a :=
  eqToIso (congrArg (edgePoint hW) (edgeOf_pairPoint_fst hW w))

/-- The second side, as an object of the homotopy category. -/
abbrev pairSndIso :
    edgePoint hW (edgeOf (pinned (plane W)) (pairPoint hW w) 1 2) ≅
      sectionHo (c := edgeShape y z) hW b :=
  eqToIso (congrArg (edgePoint hW) (edgeOf_pairPoint_snd hW w))

/-- The long side, as an object of the homotopy category. -/
abbrev pairCompIso :
    edgePoint hW (edgeOf (pinned (plane W)) (pairPoint hW w) 0 2) ≅
      sectionHo (c := edgeShape x z) hW d :=
  eqToIso (congrArg (edgePoint hW) (edgeOf_pairPoint_comp hW w))

variable (hW)

/-- **Composites go to pastings.** -/
theorem fibreClass_compObj
    (hcomp : ∀ c p, IsCompleteSegalSpace (((chainFibre W).obj c).obj p)) (A : a ⟶ a') (B : b ⟶ b') :
    (pairCompIso w).hom ≫ fibreClass (c := edgeShape x z) hW ((CompObj.comp w w').obj (A, B)) ≫
        (pairCompIso w').inv =
      paste (isMarked_plane hW).isPinned (by decide) (by decide) (by decide) (by decide)
        ((pairFstIso w).hom ≫ fibreClass (c := edgeShape x y) hW A ≫ (pairFstIso w').inv)
        ((pairSndIso w).hom ≫ fibreClass (c := edgeShape y z) hW B ≫ (pairSndIso w').inv) := by
  have key : ∀ (t : levelPoint (pinned (plane W)) 2), triangleOf (pinned (plane W)) t 0 1 2 = t :=
    fun t => (congrArg (fun θ : ⦋2⦌ ⟶ ⦋2⦌ => levelMap θ t)
      (by decide : SimplexCategory.mkOfLeComp (0 : Fin 3) (0 ⊔ 1) (0 ⊔ 1 ⊔ 2) le_sup_left
        le_sup_left = 𝟙 _)).trans (by simp [levelMap])
  let Q := (CompObj.pairFun w w').inv.obj (A, B)
  let i := (CompObj.pairFun w w').asEquivalence.counitIso.app (A, B)
  let hP := (isMarked_plane hW).isPinned
  let u : (⟨pairPoint hW w⟩ : HoPoint (hP.segal 2)) ⟶ ⟨pairPoint hW w'⟩ :=
    fibreClass (c := (pairShape hW x y z).shape) hW Q
  let v : hP.Cell (triangleOf _ (pairPoint hW w) 0 1 2) (triangleOf _ (pairPoint hW w') 0 1 2) :=
    eqToHom (congrArg HoPoint.mk (key (pairPoint hW w))) ≫ u ≫
      eqToHom (congrArg HoPoint.mk (key (pairPoint hW w')).symm)
  have hv : HoPoint.arrow v = HoPoint.arrow (fibreClass hW Q) := HoPoint.arrow_congr _ u _
  have hA := (fibreClass_eq_iff hW hcomp).2 ⟨(CategoryTheory.Prod.fst _ _).mapIso i⟩
  have hB := (fibreClass_eq_iff hW hcomp).2 ⟨(CategoryTheory.Prod.snd _ _).mapIso i⟩
  rw [paste_eq_face hP v ?_ ?_]
  · refine HoPoint.arrow_injective ((arrow_eqToIso_conj
      (congrArg (edgePoint hW) (edgeOf_pairPoint_comp hW w))
      (congrArg (edgePoint hW) (edgeOf_pairPoint_comp hW w'))
      (fibreClass (c := edgeShape x z) hW ((CompObj.comp w w').obj (A, B)))).trans ?_)
    refine Eq.trans ?_ (((IsPinned.arrow_face hP _ _ _ v).trans
      (congrArg (HoArrow.map _) hv)).symm)
    exact (arrow_fibreClass_imageHom hW (pairShape hW x y z).compMap w.comp_eq w'.comp_eq Q).trans
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => HoArrow.map ((pinned (plane W)).map θ.op) _) mkOfLe_long)
  · refine HoPoint.arrow_injective (((IsPinned.arrow_face hP _ _ _ v).trans
      (congrArg (HoArrow.map _) hv)).trans (Eq.trans ?_ (arrow_eqToIso_conj
      (congrArg (edgePoint hW) (edgeOf_pairPoint_fst hW w))
      (congrArg (edgePoint hW) (edgeOf_pairPoint_fst hW w'))
      (fibreClass (c := edgeShape x y) hW A)).symm))
    refine Eq.trans ?_ (congrArg HoPoint.arrow hA)
    exact (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => HoArrow.map ((pinned (plane W)).map θ.op) _)
      subinterval_fst.symm).trans
      (arrow_fibreClass_imageHom hW (pairShape hW x y z).fstMap w.fst_eq w'.fst_eq Q).symm
  · refine HoPoint.arrow_injective (((IsPinned.arrow_face hP _ _ _ v).trans
      (congrArg (HoArrow.map _) hv)).trans (Eq.trans ?_ (arrow_eqToIso_conj
      (congrArg (edgePoint hW) (edgeOf_pairPoint_snd hW w))
      (congrArg (edgePoint hW) (edgeOf_pairPoint_snd hW w'))
      (fibreClass (c := edgeShape y z) hW B)).symm))
    refine Eq.trans ?_ (congrArg HoPoint.arrow hB)
    exact (congrArg (fun θ : ⦋1⦌ ⟶ ⦋2⦌ => HoArrow.map ((pinned (plane W)).map θ.op) _)
      HigherCat.subinterval_one_one_eq_δ.symm).trans
      (arrow_fibreClass_imageHom hW (pairShape hW x y z).sndMap w.snd_eq w'.snd_eq Q).symm

/-- The arrow of the cell of a composite is that of the pasting. -/
theorem arrow_fibreClass_compObj
    (hcomp : ∀ c p, IsCompleteSegalSpace (((chainFibre W).obj c).obj p)) (A : a ⟶ a') (B : b ⟶ b')
    {φ : edgePoint hW (edgeOf _ (pairPoint hW w) 0 1) ⟶
      edgePoint hW (edgeOf _ (pairPoint hW w') 0 1)}
    {ψ : edgePoint hW (edgeOf _ (pairPoint hW w) 1 2) ⟶
      edgePoint hW (edgeOf _ (pairPoint hW w') 1 2)}
    (hA : HoPoint.arrow (fibreClass (c := edgeShape x y) hW A) = HoPoint.arrow φ)
    (hB : HoPoint.arrow (fibreClass (c := edgeShape y z) hW B) = HoPoint.arrow ψ) :
    HoPoint.arrow (fibreClass (c := edgeShape x z) hW ((CompObj.comp w w').obj (A, B))) =
      HoPoint.arrow (paste (isMarked_plane hW).isPinned (by decide) (by decide) (by decide)
        (by decide) φ ψ) := by
  obtain rfl := HoPoint.arrow_injective ((arrow_eqToIso_conj
    (congrArg (edgePoint hW) (edgeOf_pairPoint_fst hW w))
    (congrArg (edgePoint hW) (edgeOf_pairPoint_fst hW w'))
    (fibreClass (c := edgeShape x y) hW A)).trans hA)
  obtain rfl := HoPoint.arrow_injective ((arrow_eqToIso_conj
    (congrArg (edgePoint hW) (edgeOf_pairPoint_snd hW w))
    (congrArg (edgePoint hW) (edgeOf_pairPoint_snd hW w'))
    (fibreClass (c := edgeShape y z) hW B)).trans hB)
  rw [← fibreClass_compObj hW w w' hcomp A B]
  exact (arrow_eqToIso_conj (congrArg (edgePoint hW) (edgeOf_pairPoint_comp hW w))
    (congrArg (edgePoint hW) (edgeOf_pairPoint_comp hW w')) _).symm

end Paste

/-- Composites of morphisms with equal arrows have equal arrows. -/
theorem arrow_comp_congr {Z : SimplicialObject SSet.{0}} {hZ : IsSegalSpace Z}
    {p q r p' q' r' : HoPoint hZ} {f : p ⟶ q} {g : q ⟶ r} {f' : p' ⟶ q'} {g' : q' ⟶ r'}
    (hf : HoPoint.arrow f = HoPoint.arrow f') (hg : HoPoint.arrow g = HoPoint.arrow g') :
    HoPoint.arrow (f ≫ g) = HoPoint.arrow (f' ≫ g') :=
  (hf ▸ hg ▸ HoPoint.isComposite_arrow f g).unique hZ (HoPoint.isComposite_arrow f' g')

include hW in
/-- Objects of a fibre with one point are equal. -/
theorem eq_of_sectionPoint_eq {c : ChainShape (Objects W)} {a a' : FibreBicat hW c}
    (h : sectionPoint c a.mark = sectionPoint c a'.mark) : a = a' := by
  obtain ⟨z⟩ := a
  obtain ⟨z'⟩ := a'
  exact congrArg MarkedBicat.mk
    ((isComponentInclusion_sectionCells c (op ⦋0⦌)).injective _ h)

/-- Two opposite cells between edges given by an adjunction in the fibre over their ends. -/
def IsRightAdjointCell (x y : Objects W) {s t : levelPoint (pinned (plane W)) 1}
    (α : edgePoint hW s ⟶ edgePoint hW t) (β : edgePoint hW t ⟶ edgePoint hW s) : Prop :=
  ∃ (a a' : FibreBicat hW (edgeShape x y)) (A : a ⟶ a') (B : a' ⟶ a), Nonempty (A ⊣ B) ∧
    HoPoint.arrow (fibreClass (c := edgeShape x y) hW A) = HoPoint.arrow α ∧
    HoPoint.arrow (fibreClass (c := edgeShape x y) hW B) = HoPoint.arrow β

variable {x y z : Objects W} {s t r : levelPoint (pinned (plane W)) 1}
  {α : edgePoint hW s ⟶ edgePoint hW t} {β : edgePoint hW t ⟶ edgePoint hW s}

/-- The objects carrying adjoint cells have their edges as points. -/
theorem sectionPoint_eq_of_arrow_eq {a a' : FibreBicat hW (edgeShape x y)} {A : a ⟶ a'}
    (hA : HoPoint.arrow (fibreClass (c := edgeShape x y) hW A) = HoPoint.arrow α) :
    sectionPoint (edgeShape x y) a.mark = s ∧ sectionPoint (edgeShape x y) a'.mark = t :=
  ⟨congrArg HoPoint.point (HoPoint.eq_of_arrow_eq_left hA),
    congrArg HoPoint.point (HoPoint.eq_of_arrow_eq_right hA)⟩

variable {hW} (hcomp : ∀ c p, IsCompleteSegalSpace (((chainFibre W).obj c).obj p))

include hcomp in
/-- The second cell is determined by the first. -/
theorem IsRightAdjointCell.unique {β' : edgePoint hW t ⟶ edgePoint hW s}
    (h : IsRightAdjointCell hW x y α β) (h' : IsRightAdjointCell hW x y α β') : β = β' := by
  obtain ⟨a, a', A, B, hAB, hA, hB⟩ := h
  obtain ⟨b, b', A', B', hAB', hA', hB'⟩ := h'
  obtain rfl := eq_of_sectionPoint_eq hW
    ((sectionPoint_eq_of_arrow_eq hW hA).1.trans (sectionPoint_eq_of_arrow_eq hW hA').1.symm)
  obtain rfl := eq_of_sectionPoint_eq hW
    ((sectionPoint_eq_of_arrow_eq hW hA).2.trans (sectionPoint_eq_of_arrow_eq hW hA').2.symm)
  have e := HoPoint.arrow_injective (hA'.trans hA.symm)
  exact HoPoint.arrow_injective (hB.symm.trans
    ((congrArg HoPoint.arrow (AreAdjointCells.unique hcomp ⟨A, B, hAB, rfl, rfl⟩
      ⟨A', B', hAB', e, rfl⟩)).trans hB'))

include hcomp in
/-- The cells of composites of adjunctions. -/
theorem IsRightAdjointCell.comp {α' : edgePoint hW t ⟶ edgePoint hW r}
    {β' : edgePoint hW r ⟶ edgePoint hW t} (h : IsRightAdjointCell hW x y α β)
    (h' : IsRightAdjointCell hW x y α' β') : IsRightAdjointCell hW x y (α ≫ α') (β' ≫ β) := by
  obtain ⟨a, a', A, B, hAB, hA, hB⟩ := h
  obtain ⟨b, b', A', B', hAB', hA', hB'⟩ := h'
  obtain rfl := eq_of_sectionPoint_eq hW
    ((sectionPoint_eq_of_arrow_eq hW hA).2.trans (sectionPoint_eq_of_arrow_eq hW hA').1.symm)
  obtain ⟨C, D, hCD, hC, hD⟩ :=
    AreAdjointCells.comp hcomp (α := fibreClass (c := edgeShape x y) hW A)
      ⟨A, B, hAB, rfl, rfl⟩ ⟨A', B', hAB', rfl, rfl⟩
  exact ⟨a, b', C, D, hCD, (congrArg HoPoint.arrow hC).trans (arrow_comp_congr hA hA'),
    (congrArg HoPoint.arrow hD).trans (arrow_comp_congr hB' hB)⟩

include hcomp in
/-- An invertible cell and its inverse. -/
theorem IsRightAdjointCell.of_iso (hs : marksOf s = ![x, y]) (ht : marksOf t = ![x, y])
    (i : edgePoint hW s ≅ edgePoint hW t) : IsRightAdjointCell hW x y i.hom i.inv := by
  obtain ⟨a, rfl⟩ := mem_range_sectionCells (edgeShape x y) s hs
  obtain ⟨a', rfl⟩ := mem_range_sectionCells (edgeShape x y) t ht
  obtain ⟨A, B, hAB, hA, hB⟩ := AreAdjointCells.of_iso (c := edgeShape x y)
    (a := ⟨a⟩) (b := ⟨a'⟩) hcomp i
  exact ⟨⟨a⟩, ⟨a'⟩, A, B, hAB, congrArg HoPoint.arrow hA, congrArg HoPoint.arrow hB⟩

/-- A cell has an adjoint cell when the 1-morphisms of the fibre over its ends have right
adjoints. -/
theorem exists_isRightAdjointCell
    (hadj : ∀ {a b : FibreBicat hW (edgeShape x y)} (A : a ⟶ b), ∃ B : b ⟶ a, Nonempty (A ⊣ B))
    (hs : marksOf s = ![x, y]) (ht : marksOf t = ![x, y])
    (α : edgePoint hW s ⟶ edgePoint hW t) : ∃ β, IsRightAdjointCell hW x y α β := by
  obtain ⟨a, rfl⟩ := mem_range_sectionCells (edgeShape x y) s hs
  obtain ⟨a', rfl⟩ := mem_range_sectionCells (edgeShape x y) t ht
  obtain ⟨A, hA⟩ := exists_fibreClass_eq hW (c := edgeShape x y) (a := ⟨a⟩) (b := ⟨a'⟩) α
  obtain ⟨B, hAB⟩ := hadj A
  exact ⟨fibreClass (c := edgeShape x y) hW B, ⟨a⟩, ⟨a'⟩, A, B, hAB,
    congrArg HoPoint.arrow hA, rfl⟩

include hcomp in
/-- **Pasting keeps adjoint cells.** -/
theorem IsRightAdjointCell.paste {T T' : levelPoint (pinned (plane W)) 2}
    (hT : marksOf T = ![x, y, z]) (hT' : marksOf T' = ![x, y, z])
    {φ : edgePoint hW (edgeOf _ T 0 1) ⟶ edgePoint hW (edgeOf _ T' 0 1)} {φ' : _ ⟶ _}
    {ψ : edgePoint hW (edgeOf _ T 1 2) ⟶ edgePoint hW (edgeOf _ T' 1 2)} {ψ' : _ ⟶ _}
    (h : IsRightAdjointCell hW x y φ φ') (h' : IsRightAdjointCell hW y z ψ ψ') :
    IsRightAdjointCell hW x z (s := edgeOf _ T 0 2) (t := edgeOf _ T' 0 2)
      (CobordismLow.DimensionTwo.DualPart.paste (isMarked_plane hW).isPinned
        (by decide) (by decide) (by decide) (by decide) φ ψ)
      (CobordismLow.DimensionTwo.DualPart.paste (isMarked_plane hW).isPinned
        (by decide) (by decide) (by decide) (by decide) φ' ψ') := by
  obtain ⟨P, rfl⟩ := mem_range_sectionCells (pairShape hW x y z).shape T hT
  obtain ⟨P', rfl⟩ := mem_range_sectionCells (pairShape hW x y z).shape T' hT'
  let w : CompObj (isSegalFamily_chainFibre hW) (pairShape hW x y z) _ _ _ := ⟨⟨P⟩, rfl, rfl, rfl⟩
  let w' : CompObj (isSegalFamily_chainFibre hW) (pairShape hW x y z) _ _ _ :=
    ⟨⟨P'⟩, rfl, rfl, rfl⟩
  obtain ⟨a, a', A, B, ⟨adjA⟩, hA, hB⟩ := h
  obtain ⟨b, b', A', B', ⟨adjB⟩, hA', hB'⟩ := h'
  obtain rfl := eq_of_sectionPoint_eq hW
    ((sectionPoint_eq_of_arrow_eq hW hA).1.trans (edgeOf_pairPoint_fst hW w))
  obtain rfl := eq_of_sectionPoint_eq hW
    ((sectionPoint_eq_of_arrow_eq hW hA).2.trans (edgeOf_pairPoint_fst hW w'))
  obtain rfl := eq_of_sectionPoint_eq hW
    ((sectionPoint_eq_of_arrow_eq hW hA').1.trans (edgeOf_pairPoint_snd hW w))
  obtain rfl := eq_of_sectionPoint_eq hW
    ((sectionPoint_eq_of_arrow_eq hW hA').2.trans (edgeOf_pairPoint_snd hW w'))
  obtain ⟨adj⟩ := CompObj.nonempty_adjunction_comp w w' adjA adjB
  exact ⟨_, _, _, _, ⟨adj⟩, arrow_fibreClass_compObj hW w w' hcomp A A' hA hA',
    arrow_fibreClass_compObj hW w' w hcomp B B' hB hB'⟩

section Plane

variable {x y z : PlaneBicat hW}

/-- The marks of a 1-morphism of the plane. -/
theorem marksOf_planeEdge (f : x ⟶ y) : marksOf f.edge = ![x.mark, y.mark] :=
  marksOf_edge (isSegalSpace_plane_row hW) (isSegalSpace_plane_column hW) f

/-- The chosen triangle over two 1-morphisms has their ends as marks. -/
theorem marksOf_filler (f : x ⟶ y) (g : y ⟶ z) :
    marksOf (filler f g) = ![x.mark, y.mark, z.mark] := by
  have h₁ := markAt_eq_of_cell (h := isMarked_plane hW) (by decide : (0 : Fin 3) ≤ 1)
    (fillerFirst f g).hom
  have h₂ := markAt_eq_of_cell (h := isMarked_plane hW) (by decide : (1 : Fin 3) ≤ 2)
    (fillerSecond f g).hom
  exact funext fun v => match v with
    | (0 : Fin 3) => (marksOf_levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) _ 0).symm.trans h₁.1
    | (1 : Fin 3) => (marksOf_levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) _ 0).symm.trans h₁.2
    | (2 : Fin 3) => (marksOf_levelMap (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) _ 0).symm.trans h₂.2

/-- The sides of the chosen triangle. -/
theorem marksOf_fillerSides (f : x ⟶ y) (g : y ⟶ z) :
    marksOf (edgeOf _ (filler f g) 0 1) = ![x.mark, y.mark] ∧
      marksOf (edgeOf _ (filler f g) 1 2) = ![y.mark, z.mark] := by
  refine ⟨funext fun v => (marksOf_levelMap _ _ v).trans ?_,
    funext fun v => (marksOf_levelMap _ _ v).trans ?_⟩ <;>
  · rw [marksOf_filler]
    match v with
    | (0 : Fin 2) => rfl
    | (1 : Fin 2) => rfl

include hcomp in
/-- **Horizontal composition keeps adjoint cells.** -/
theorem isRightAdjointCell_horCell {f f' : x ⟶ y} {g g' : y ⟶ z} {φ : f ⟶ f'} {φ' : f' ⟶ f}
    {ψ : g ⟶ g'} {ψ' : g' ⟶ g} (h₁ : IsRightAdjointCell hW x.mark y.mark φ φ')
    (h₂ : IsRightAdjointCell hW y.mark z.mark ψ ψ') :
    IsRightAdjointCell hW x.mark z.mark (horCell φ ψ) (horCell φ' ψ') := by
  have h₁' := IsRightAdjointCell.comp hcomp (.of_iso hcomp (marksOf_fillerSides f g).1
      (marksOf_planeEdge f) (fillerFirst f g))
    (IsRightAdjointCell.comp hcomp h₁ (.of_iso hcomp (marksOf_planeEdge f')
      (marksOf_fillerSides f' g').1 (fillerFirst f' g').symm))
  have h₂' := IsRightAdjointCell.comp hcomp (.of_iso hcomp (marksOf_fillerSides f g).2
      (marksOf_planeEdge g) (fillerSecond f g))
    (IsRightAdjointCell.comp hcomp h₂ (.of_iso hcomp (marksOf_planeEdge g')
      (marksOf_fillerSides f' g').2 (fillerSecond f' g').symm))
  have := IsRightAdjointCell.paste hcomp (marksOf_filler f g) (marksOf_filler f' g') h₁' h₂'
  simp only [horCell, bracket, Category.assoc, Iso.symm_hom, Iso.symm_inv] at this ⊢
  exact this

/-- A 2-morphism of the plane as a cell between edges. -/
abbrev planeCell {f g : x ⟶ y} (e : f ≅ g) : edgePoint hW f.edge ≅ edgePoint hW g.edge :=
  ⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩

variable (hW) in
/-- Adjoint cells form an adjoint relation on the plane. -/
def planeAdjointRelation : AdjointRelation (PlaneBicat hW) where
  rel {a b _ _} α β := IsRightAdjointCell hW a.mark b.mark α β
  unique h h' := IsRightAdjointCell.unique hcomp h h'
  iso {_ _ f g} e :=
    .of_iso hcomp (marksOf_planeEdge f) (marksOf_planeEdge g) (planeCell e)
  comp h h' := IsRightAdjointCell.comp hcomp h h'
  whiskerLeft {_ _ _} f {_ _ _ _} h :=
    isRightAdjointCell_horCell hcomp
      (.of_iso hcomp (marksOf_planeEdge f) (marksOf_planeEdge f) (planeCell (Iso.refl f))) h
  whiskerRight {_ _ _ _ _} g {_ _} h :=
    isRightAdjointCell_horCell hcomp h
      (.of_iso hcomp (marksOf_planeEdge g) (marksOf_planeEdge g) (planeCell (Iso.refl g)))

include hcomp in
/-- **The reversed adjunction.**  When the 1-morphisms of the fibres over edges have right
adjoints, those of the unit and the counit of an adjunction in the plane are the counit and the
unit of the reversed adjunction. -/
theorem exists_reversed_adjunction
    (hadj : ∀ (x y : Objects W) {a b : FibreBicat hW (edgeShape x y)} (A : a ⟶ b),
      ∃ B : b ⟶ a, Nonempty (A ⊣ B)) {f : x ⟶ y} {g : y ⟶ x} (adj : f ⊣ g) :
    ∃ adj' : g ⊣ f, IsRightAdjointCell hW x.mark x.mark adj.unit adj'.counit ∧
      IsRightAdjointCell hW y.mark y.mark adj.counit adj'.unit := by
  obtain ⟨η', hη⟩ := exists_isRightAdjointCell (hadj _ _) (marksOf_planeEdge (𝟙 x))
    (marksOf_planeEdge (f ≫ g)) adj.unit
  obtain ⟨ε', hε⟩ := exists_isRightAdjointCell (hadj _ _) (marksOf_planeEdge (g ≫ f))
    (marksOf_planeEdge (𝟙 y)) adj.counit
  obtain ⟨adj', h₁, h₂⟩ := AdjointRelation.exists_adjunction
    (R := planeAdjointRelation hW hcomp) adj hη hε
  exact ⟨adj', h₂ ▸ hη, h₁ ▸ hε⟩

end Plane

end CobordismGeneral.Values
