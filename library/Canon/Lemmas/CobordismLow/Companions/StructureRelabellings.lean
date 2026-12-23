import Canon.Lemmas.CobordismLow.Companions.StructureBijections
import Canon.Lemmas.CobordismLow.Transfer.Cell

/-!
# The structural relabellings of disjoint unions of framed bordisms

Rebracketing, removal of an empty summand and exchange of summands relabel framed bordisms, each
by one map of positions, and carry a union of 2-cells to the correspondingly arranged union.

## Main definitions

* `CobordismLow.FramedBordism.Relabelling.assoc`, `leftUnit`, `rightUnit`, `braid`: the structural
  relabellings.

## Main results

* `CobordismLow.FramedBordism.Relabelling.glue_ofPosition`: relabellings by one map of positions
  glue to one by that map.
* `CobordismLow.FramedTwoCell.transfer_assoc`, `transfer_leftUnit`, `transfer_rightUnit`,
  `transfer_braid`: transfers of unions of 2-cells.
-/

open CategoryTheory Set

noncomputable section

namespace CobordismLow

namespace FramedSurface

/-- The map that moves positions by `p`, keeping height and time. -/
def movePoint (p : Ambient → Ambient) : SurfaceSpace → SurfaceSpace :=
  overPlane fun q ↦ p q.2.2

/-- The values of a map of positions. -/
theorem movePoint_apply (p : Ambient → Ambient) (q : SurfaceSpace) :
    movePoint p q = (q.1, (q.2.1, p q.2.2)) :=
  rfl

variable {S T U A B : FramedSurface}

/-- A surface without points maps framedly everywhere. -/
theorem isFramedMap_of_eq_empty (h : S.carrier = ∅) (f : SurfaceSpace → SurfaceSpace) :
    IsFramedMap f S T :=
  ⟨fun q hq ↦ absurd (h ▸ hq) (notMem_empty q), fun q hq ↦ absurd (h ▸ hq) (notMem_empty q),
    fun q hq ↦ absurd (h ▸ hq) (notMem_empty q)⟩

/-- A map of positions given on the two summands is framed on the union. -/
theorem isFramedMap_splitPoint {f g : Ambient → Ambient}
    (hf : IsFramedMap (movePoint f) S U) (hg : IsFramedMap (movePoint g) T U) :
    IsFramedMap (movePoint (splitPoint f g)) (S.disjUnion T) U :=
  .of_surfaceTag (hf.congr fun p _ ↦ by simp [movePoint, overPlane, surfaceTag])
    (hg.congr fun p _ ↦ by simp [movePoint, overPlane, surfaceTag])

/-- A tagged map of positions is framed into the first summand of a union. -/
theorem isFramedMap_pointTag_zero_comp {f : Ambient → Ambient}
    (hf : IsFramedMap (movePoint f) S T) :
    IsFramedMap (movePoint (pointTag 0 ∘ f)) S (T.disjUnion U) :=
  (isFramedMap_surfaceTag_left T U).comp hf

/-- A tagged map of positions is framed into the second summand of a union. -/
theorem isFramedMap_pointTag_one_comp {f : Ambient → Ambient}
    (hf : IsFramedMap (movePoint f) S U) :
    IsFramedMap (movePoint (pointTag 1 ∘ f)) S (T.disjUnion U) :=
  (isFramedMap_surfaceTag_right T U).comp hf

variable (S T U)

/-- Rebracketing to the right is framed. -/
theorem isFramedMap_assoc : IsFramedMap (movePoint assocPoint) ((S.disjUnion T).disjUnion U)
    (S.disjUnion (T.disjUnion U)) :=
  isFramedMap_splitPoint
    (isFramedMap_splitPoint (isFramedMap_surfaceTag_left S _)
      (isFramedMap_pointTag_one_comp (isFramedMap_surfaceTag_left T U)))
    (isFramedMap_pointTag_one_comp (isFramedMap_surfaceTag_right T U))

/-- Rebracketing to the left is framed. -/
theorem isFramedMap_assocInv : IsFramedMap (movePoint assocInvPoint)
    (S.disjUnion (T.disjUnion U)) ((S.disjUnion T).disjUnion U) :=
  isFramedMap_splitPoint (isFramedMap_pointTag_zero_comp (isFramedMap_surfaceTag_left S T))
    (isFramedMap_splitPoint (isFramedMap_pointTag_zero_comp (isFramedMap_surfaceTag_right S T))
      (isFramedMap_surfaceTag_right _ U))

/-- The exchange of summands is framed. -/
theorem isFramedMap_braid : IsFramedMap (movePoint braidPoint) (S.disjUnion T) (T.disjUnion S) :=
  isFramedMap_splitPoint (isFramedMap_surfaceTag_right T S) (isFramedMap_surfaceTag_left T S)

/-- The rebracketing of three surfaces. -/
def PlaneMap.assoc : PlaneMap ((S.disjUnion T).disjUnion U) (S.disjUnion (T.disjUnion U)) where
  pos q := assocPoint q.2.2
  posInv q := assocInvPoint q.2.2
  isFramedMap := isFramedMap_assoc S T U
  isFramedMap_inv := isFramedMap_assocInv S T U
  left_inv q hq := by
    rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, -, rfl⟩
    · rcases (mem_disjUnion _ _).1 hp with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;>
        simp [overPlane, surfaceTag, assocPoint, assocInvPoint]
    · simp [overPlane, surfaceTag, assocPoint, assocInvPoint]
  right_inv q hq := by
    rcases (mem_disjUnion _ _).1 hq with ⟨p, -, rfl⟩ | ⟨p, hp, rfl⟩
    · simp [overPlane, surfaceTag, assocPoint, assocInvPoint]
    · rcases (mem_disjUnion _ _).1 hp with ⟨r, -, rfl⟩ | ⟨r, -, rfl⟩ <;>
        simp [overPlane, surfaceTag, assocPoint, assocInvPoint]

/-- The exchange of two surfaces. -/
def PlaneMap.braid : PlaneMap (S.disjUnion T) (T.disjUnion S) where
  pos q := braidPoint q.2.2
  posInv q := braidPoint q.2.2
  isFramedMap := isFramedMap_braid S T
  isFramedMap_inv := isFramedMap_braid T S
  left_inv q hq := by
    rcases (mem_disjUnion _ _).1 hq with ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩ <;>
      simp [overPlane, surfaceTag, braidPoint]
  right_inv q hq := by
    rcases (mem_disjUnion _ _).1 hq with ⟨p, -, rfl⟩ | ⟨p, -, rfl⟩ <;>
      simp [overPlane, surfaceTag, braidPoint]

variable {S T U}

/-- The removal of a first summand without points. -/
def PlaneMap.leftUnit (h : A.carrier = ∅) : PlaneMap (A.disjUnion S) S where
  pos q := unshiftCoords q.2.2
  posInv q := pointTag 1 q.2.2
  isFramedMap := .of_surfaceTag (isFramedMap_of_eq_empty h _)
    ((isFramedMap_id S).congr fun p _ ↦ by simp [overPlane, surfaceTag, unshiftCoords_pointTag])
  isFramedMap_inv := isFramedMap_surfaceTag_right A S
  left_inv q hq := by
    rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, -, rfl⟩
    · exact absurd (h ▸ hp) (notMem_empty p)
    · simp [overPlane, surfaceTag, unshiftCoords_pointTag]
  right_inv q _ := by simp [overPlane, unshiftCoords_pointTag]

/-- The removal of a second summand without points. -/
def PlaneMap.rightUnit (h : A.carrier = ∅) : PlaneMap (S.disjUnion A) S where
  pos q := unshiftCoords q.2.2
  posInv q := pointTag 0 q.2.2
  isFramedMap := .of_surfaceTag
    ((isFramedMap_id S).congr fun p _ ↦ by simp [overPlane, surfaceTag, unshiftCoords_pointTag])
    (isFramedMap_of_eq_empty h _)
  isFramedMap_inv := isFramedMap_surfaceTag_left S A
  left_inv q hq := by
    rcases (mem_disjUnion _ _).1 hq with ⟨p, -, rfl⟩ | ⟨p, hp, rfl⟩
    · simp [overPlane, surfaceTag, unshiftCoords_pointTag]
    · exact absurd (h ▸ hp) (notMem_empty p)
  right_inv q _ := by simp [overPlane, unshiftCoords_pointTag]

end FramedSurface

open FramedSurface FramedPoints

variable {X X' X'' Y Y' Y'' Z Z' Z'' : FramedPoints}

/-- The sheet of the empty manifold has no points. -/
theorem sheet_empty_carrier : FramedPoints.empty.sheet.carrier = ∅ :=
  eq_empty_of_forall_notMem fun q hq ↦ FramedPoints.notMem_empty q.2.2 hq

namespace FramedBordism.Relabelling

variable {e : X.Bijection X'} {e' : Y.Bijection Y'} {e'' : Z.Bijection Z'}
  {M : FramedBordism X Y} {N : FramedBordism X' Y'} {p : Ambient → Ambient}

/-- A relabelling by one map of positions. -/
def ofPosition (e : X.Bijection X') (e' : Y.Bijection Y')
    (P : PlaneMap M.toSurface N.toSurface) (p p' : Ambient → Ambient)
    (hp : ∀ q, P.pos q = p q.2.2) (hp' : ∀ q, P.posInv q = p' q.2.2)
    (hL : M.length = N.length) (he : EqOn e.toFun p X.carrier) (he' : EqOn e'.toFun p Y.carrier) :
    Relabelling e e' M N where
  pos q := p q.2
  posInv q := p' q.2
  isFramedMap := P.isFramedMap.congr fun q _ ↦ by simp [overPlane, hp]
  isFramedMap_inv := P.isFramedMap_inv.congr fun q _ ↦ by simp [overPlane, hp']
  left_inv q hq := by
    have h := P.left_inv hq
    simp only [overPlane, hp, hp'] at h ⊢
    exact h
  right_inv q hq := by
    have h := P.right_inv hq
    simp only [overPlane, hp, hp'] at h ⊢
    exact h
  length_eq := hL
  exists_collar := by
    obtain ⟨δ, hδ, h⟩ := M.exists_mem_points
    exact ⟨δ, hδ, fun q hq ↦ ⟨fun ht ↦ (he ((h q hq).1 ht)).symm,
      fun ht ↦ (he' ((h q hq).2 ht)).symm⟩⟩

/-- The rebracketing of a union of three bordisms. -/
def assoc (M : FramedBordism X X') (N : FramedBordism Y Y') (P : FramedBordism Z Z') :
    Relabelling (Bijection.assoc X Y Z) (Bijection.assoc X' Y' Z') ((M.disjUnion N).disjUnion P)
      (M.disjUnion (N.disjUnion P)) :=
  ofPosition _ _ (PlaneMap.assoc M.toSurface N.toSurface P.toSurface) assocPoint assocInvPoint
    (fun _ ↦ rfl) (fun _ ↦ rfl) (max_assoc _ _ _) (fun _ hu ↦ Bijection.toFun_assoc hu)
    fun _ hu ↦ Bijection.toFun_assoc hu

/-- The removal of an empty first summand from a bordism. -/
def leftUnit (M : FramedBordism X Y) :
    Relabelling (Bijection.leftUnit X) (Bijection.leftUnit Y)
      ((FramedBordism.id FramedPoints.empty).disjUnion M) M :=
  ofPosition _ _ (PlaneMap.leftUnit sheet_empty_carrier) unshiftCoords (pointTag 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (max_eq_right M.length_nonneg)
    (fun _ hu ↦ Bijection.toFun_leftUnit hu) fun _ hu ↦ Bijection.toFun_leftUnit hu

/-- The removal of an empty second summand from a bordism. -/
def rightUnit (M : FramedBordism X Y) :
    Relabelling (Bijection.rightUnit X) (Bijection.rightUnit Y)
      (M.disjUnion (FramedBordism.id FramedPoints.empty)) M :=
  ofPosition _ _ (PlaneMap.rightUnit sheet_empty_carrier) unshiftCoords (pointTag 0)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (max_eq_left M.length_nonneg)
    (fun _ hu ↦ Bijection.toFun_rightUnit hu) fun _ hu ↦ Bijection.toFun_rightUnit hu

/-- The exchange of the summands of a union of two bordisms. -/
def braid (M : FramedBordism X X') (N : FramedBordism Y Y') :
    Relabelling (Bijection.braid X Y) (Bijection.braid X' Y') (M.disjUnion N) (N.disjUnion M) :=
  ofPosition _ _ (PlaneMap.braid M.toSurface N.toSurface) braidPoint braidPoint
    (fun _ ↦ rfl) (fun _ ↦ rfl) (max_comm _ _) (fun _ hu ↦ Bijection.toFun_braid hu)
    fun _ hu ↦ Bijection.toFun_braid hu

/-- The map of the rebracketing. -/
theorem toFun_assoc (M : FramedBordism X X') (N : FramedBordism Y Y') (P : FramedBordism Z Z') :
    (assoc M N P).toFun = movePoint assocPoint :=
  rfl

/-- The map of the inverse rebracketing. -/
theorem toFun_assoc_symm (M : FramedBordism X X') (N : FramedBordism Y Y')
    (P : FramedBordism Z Z') : (assoc M N P).symm.toFun = movePoint assocInvPoint :=
  rfl

/-- The map of the removal of an empty first summand. -/
theorem toFun_leftUnit (M : FramedBordism X Y) :
    (leftUnit M).toFun = movePoint unshiftCoords :=
  rfl

/-- The map of the removal of an empty second summand. -/
theorem toFun_rightUnit (M : FramedBordism X Y) :
    (rightUnit M).toFun = movePoint unshiftCoords :=
  rfl

/-- The map of the exchange. -/
theorem toFun_braid (M : FramedBordism X X') (N : FramedBordism Y Y') :
    (braid M N).toFun = movePoint braidPoint :=
  rfl

/-- Two relabellings by one map of positions glue to one by that map. -/
theorem glue_ofPosition {A : FramedBordism Y Z} {A' : FramedBordism Y' Z'}
    (r : Relabelling e e' M N) (s : Relabelling e' e'' A A') (hr : r.toFun = movePoint p)
    (hs : s.toFun = movePoint p) : (r.glue s).toFun = movePoint p := by
  funext q
  rcases le_or_gt q.2.1 M.length with h | h
  · rw [toFun_glue_left _ _ h, hr]
  · rw [toFun_glue_right _ _ h]
    exact congrArg (fun w : Ambient ↦ ((q.1, (q.2.1, w)) : SurfaceSpace))
      (congrArg (·.2.2) (congrFun hs (q.1, (q.2.1 - M.length, q.2.2))))

end FramedBordism.Relabelling

namespace FramedTwoBordism

open FramedBordism

variable {e : X.Bijection X'} {e' : Y.Bijection Y'} {M N : FramedBordism X Y}
  {M' N' : FramedBordism X' Y'} {r : Relabelling e e' M M'} {r' : Relabelling e e' N N'}
  {S : FramedTwoBordism M N} {T : FramedTwoBordism M' N'} {p : Ambient → Ambient}

/-- An isomorphism over the plane by one map of positions is a transfer along relabellings by
that map. -/
theorem isTransfer_ofPosition (P : PlaneMap S.toSurface T.toSurface)
    (hP : ∀ q, P.pos q = p q.2.2) (hr : ∀ q, r.pos q = p q.2) (hr' : ∀ q, r'.pos q = p q.2)
    (he : EqOn e.toFun p X.carrier) (he' : EqOn e'.toFun p Y.carrier) : IsTransfer r r' S T := by
  obtain ⟨R, δ, hδ, h⟩ := S.exists_mem_ends
  exact ⟨P, R, δ, hδ, fun q hq ↦ ⟨fun ht ↦ (hP q).trans (he ((h q hq).1 ht)).symm,
    fun ht ↦ (hP q).trans (he' ((h q hq).2.1 ht)).symm,
    fun _ ↦ (hP q).trans (hr q.2).symm, fun _ ↦ (hP q).trans (hr' q.2).symm⟩⟩

end FramedTwoBordism

namespace FramedTwoCell

open FramedBordism FramedTwoBordism

/-- Rebracketing carries a union of three 2-cells to the rebracketed union. -/
theorem transfer_assoc {M M₁ : FramedBordism X X'} {N N₁ : FramedBordism Y Y'}
    {P P₁ : FramedBordism Z Z'} (x : M ⟶ M₁) (y : N ⟶ N₁) (z : P ⟶ P₁) :
    transfer (Relabelling.assoc M N P) (Relabelling.assoc M₁ N₁ P₁)
      (disjUnion (disjUnion x y) z) = disjUnion x (disjUnion y z) := by
  obtain ⟨S, rfl⟩ := exists_rep x
  obtain ⟨T, rfl⟩ := exists_rep y
  obtain ⟨U, rfl⟩ := exists_rep z
  simp only [disjUnion_mk]
  exact transfer_mk (isTransfer_ofPosition (PlaneMap.assoc _ _ _) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ hu ↦ Bijection.toFun_assoc hu) fun _ hu ↦ Bijection.toFun_assoc hu)

/-- Exchange carries a union of two 2-cells to the exchanged union. -/
theorem transfer_braid {M M₁ : FramedBordism X X'} {N N₁ : FramedBordism Y Y'} (x : M ⟶ M₁)
    (y : N ⟶ N₁) :
    transfer (Relabelling.braid M N) (Relabelling.braid M₁ N₁) (disjUnion x y) =
      disjUnion y x := by
  obtain ⟨S, rfl⟩ := exists_rep x
  obtain ⟨T, rfl⟩ := exists_rep y
  simp only [disjUnion_mk]
  exact transfer_mk (isTransfer_ofPosition (PlaneMap.braid _ _) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ hu ↦ Bijection.toFun_braid hu) fun _ hu ↦ Bijection.toFun_braid hu)

/-- The removal of an empty first summand carries a 2-cell beside an identity to itself. -/
theorem transfer_leftUnit {M N : FramedBordism X Y} (x : M ⟶ N) :
    transfer (Relabelling.leftUnit M) (Relabelling.leftUnit N)
      (disjUnion (𝟙 (FramedBordism.id FramedPoints.empty)) x) = x := by
  obtain ⟨S, rfl⟩ := exists_rep x
  rw [show 𝟙 (FramedBordism.id FramedPoints.empty) = mk (FramedTwoBordism.id _) from rfl,
    disjUnion_mk]
  exact transfer_mk (isTransfer_ofPosition (PlaneMap.leftUnit sheet_empty_carrier) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ hu ↦ Bijection.toFun_leftUnit hu)
    fun _ hu ↦ Bijection.toFun_leftUnit hu)

/-- The removal of an empty second summand carries a 2-cell beside an identity to itself. -/
theorem transfer_rightUnit {M N : FramedBordism X Y} (x : M ⟶ N) :
    transfer (Relabelling.rightUnit M) (Relabelling.rightUnit N)
      (disjUnion x (𝟙 (FramedBordism.id FramedPoints.empty))) = x := by
  obtain ⟨S, rfl⟩ := exists_rep x
  rw [show 𝟙 (FramedBordism.id FramedPoints.empty) = mk (FramedTwoBordism.id _) from rfl,
    disjUnion_mk]
  exact transfer_mk (isTransfer_ofPosition (PlaneMap.rightUnit sheet_empty_carrier) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ hu ↦ Bijection.toFun_rightUnit hu)
    fun _ hu ↦ Bijection.toFun_rightUnit hu)

end FramedTwoCell

end CobordismLow
