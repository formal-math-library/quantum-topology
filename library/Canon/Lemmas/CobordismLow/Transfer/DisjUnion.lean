import Canon.CobordismLow.Framed.DisjointUnion
import Canon.CobordismLow.Framed.Relabelling

/-!
# Disjoint unions of bijections, relabellings and transfers

A rule for positions on each of two summands gives one on their disjoint union, which keeps the
tags. Through it framed maps over the plane, bijections of framed points, relabellings and
transfers of framed 2-bordisms pass to disjoint unions.

## Main definitions

* `CobordismLow.splitPoint`: the map of positions that is one map on either tag.
* `CobordismLow.tagPoint`: two maps of positions put side by side.
* `CobordismLow.FramedPoints.Bijection.disjUnion`: the union of two bijections.
* `CobordismLow.FramedSurface.PlaneMap.disjUnion`: the union of two maps over the plane.
* `CobordismLow.FramedBordism.Relabelling.disjUnion`: the union of two relabellings.

## Main results

* `CobordismLow.FramedSurface.IsFramedMap.of_surfaceTag`: framed maps out of a union.
* `CobordismLow.FramedTwoBordism.IsTransfer.disjUnion`: transfers of unions.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- The map of positions which is `f` on the points tagged by `0` and `g` on those tagged by `1`,
the tags being removed first. -/
def splitPoint (f g : Ambient → Ambient) (u : Ambient) : Ambient :=
  if firstCoord u < 1 / 2 then f (unshiftCoords u) else g (unshiftCoords u)

/-- On a point tagged by `0` the first map acts. -/
@[simp]
theorem splitPoint_left (f g : Ambient → Ambient) (u : Ambient) :
    splitPoint f g (pointTag 0 u) = f u := by
  rw [splitPoint, if_pos (by rw [firstCoord_pointTag]; norm_num), unshiftCoords_pointTag]

/-- On a point tagged by `1` the second map acts. -/
@[simp]
theorem splitPoint_right (f g : Ambient → Ambient) (u : Ambient) :
    splitPoint f g (pointTag 1 u) = g u := by
  rw [splitPoint, if_neg (by rw [firstCoord_pointTag]; norm_num), unshiftCoords_pointTag]

/-- Two maps of positions side by side: `f` on the points tagged by `0` and `g` on those tagged by
`1`, the tags being kept. -/
def tagPoint (f g : Ambient → Ambient) : Ambient → Ambient :=
  splitPoint (pointTag 0 ∘ f) (pointTag 1 ∘ g)

/-- On a point tagged by `0` the first map acts. -/
theorem tagPoint_left (f g : Ambient → Ambient) (u : Ambient) :
    tagPoint f g (pointTag 0 u) = pointTag 0 (f u) := by
  simp [tagPoint]

/-- On a point tagged by `1` the second map acts. -/
theorem tagPoint_right (f g : Ambient → Ambient) (u : Ambient) :
    tagPoint f g (pointTag 1 u) = pointTag 1 (g u) := by
  simp [tagPoint]

namespace FramedPoints

variable {X X' Y Y' : FramedPoints}

/-- The points of a union. -/
theorem mem_carrier_disjUnion {x : Ambient} : x ∈ (X.disjUnion Y).carrier ↔
    (∃ u ∈ X.carrier, pointTag 0 u = x) ∨ ∃ u ∈ Y.carrier, pointTag 1 u = x := by
  simp [disjUnion, pointTagEmbedding]

/-- The bases at the points of the first summand. -/
theorem frame_disjUnion_pointTag_zero (u : Ambient) :
    (X.disjUnion Y).frame (pointTag 0 u) = X.frame u := by
  show Function.extend (pointTag 0) X.frame 0 (pointTag 0 u) +
    Function.extend (pointTag 1) Y.frame 0 (pointTag 0 u) = X.frame u
  rw [(injective_pointTag 0).extend_apply, Function.extend_apply' _ _ _
    fun ⟨v, hv⟩ ↦ pointTag_ne one_ne_zero v u hv]
  simp

/-- The bases at the points of the second summand. -/
theorem frame_disjUnion_pointTag_one (u : Ambient) :
    (X.disjUnion Y).frame (pointTag 1 u) = Y.frame u := by
  show Function.extend (pointTag 0) X.frame 0 (pointTag 1 u) +
    Function.extend (pointTag 1) Y.frame 0 (pointTag 1 u) = Y.frame u
  rw [(injective_pointTag 1).extend_apply, Function.extend_apply' _ _ _
    fun ⟨v, hv⟩ ↦ pointTag_ne zero_ne_one v u hv]
  simp

namespace Bijection

/-- The union of two bijections maps points to points. -/
theorem mapsTo_tagPoint (e : X.Bijection X') (f : Y.Bijection Y') :
    MapsTo (tagPoint e.toFun f.toFun) (X.disjUnion Y).carrier (X'.disjUnion Y').carrier := by
  intro x hx
  rcases mem_carrier_disjUnion.1 hx with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
  · rw [tagPoint_left]
    exact mem_carrier_disjUnion.2 (.inl ⟨_, e.mapsTo_toFun hu, rfl⟩)
  · rw [tagPoint_right]
    exact mem_carrier_disjUnion.2 (.inr ⟨_, f.mapsTo_toFun hu, rfl⟩)

/-- The disjoint union of two bijections of framed points. -/
protected def disjUnion (e : X.Bijection X') (f : Y.Bijection Y') :
    (X.disjUnion Y).Bijection (X'.disjUnion Y') where
  toEquiv :=
    { toFun := fun x ↦ ⟨_, mapsTo_tagPoint e f x.2⟩
      invFun := fun x ↦ ⟨_, mapsTo_tagPoint e.symm f.symm x.2⟩
      left_inv := fun x ↦ Subtype.ext <| by
        rcases mem_carrier_disjUnion.1 x.2 with ⟨u, hu, hx⟩ | ⟨u, hu, hx⟩
        · simp only [← hx, tagPoint_left, e.symm_toFun_toFun hu]
        · simp only [← hx, tagPoint_right, f.symm_toFun_toFun hu]
      right_inv := fun x ↦ Subtype.ext <| by
        rcases mem_carrier_disjUnion.1 x.2 with ⟨u, hu, hx⟩ | ⟨u, hu, hx⟩
        · simp only [← hx, tagPoint_left, e.toFun_symm_toFun hu]
        · simp only [← hx, tagPoint_right, f.toFun_symm_toFun hu] }
  frame_toEquiv x := by
    show (X'.disjUnion Y').frame (tagPoint e.toFun f.toFun x) = _
    rcases mem_carrier_disjUnion.1 x.2 with ⟨u, hu, hx⟩ | ⟨u, hu, hx⟩
    · rw [← hx, tagPoint_left, frame_disjUnion_pointTag_zero, frame_disjUnion_pointTag_zero,
        e.frame_toFun hu]
    · rw [← hx, tagPoint_right, frame_disjUnion_pointTag_one, frame_disjUnion_pointTag_one,
        f.frame_toFun hu]

/-- A union of bijections as a map of positions. -/
theorem toFun_disjUnion (e : X.Bijection X') (f : Y.Bijection Y') {x : Ambient}
    (hx : x ∈ (X.disjUnion Y).carrier) :
    (e.disjUnion f).toFun x = tagPoint e.toFun f.toFun x :=
  toFun_of_mem _ hx

/-- A union of bijections on the first summand. -/
theorem toFun_disjUnion_left (e : X.Bijection X') (f : Y.Bijection Y') {u : Ambient}
    (hu : u ∈ X.carrier) : (e.disjUnion f).toFun (pointTag 0 u) = pointTag 0 (e.toFun u) := by
  rw [toFun_disjUnion e f (mem_carrier_disjUnion.2 (.inl ⟨u, hu, rfl⟩)), tagPoint_left]

/-- A union of bijections on the second summand. -/
theorem toFun_disjUnion_right (e : X.Bijection X') (f : Y.Bijection Y') {u : Ambient}
    (hu : u ∈ Y.carrier) : (e.disjUnion f).toFun (pointTag 1 u) = pointTag 1 (f.toFun u) := by
  rw [toFun_disjUnion e f (mem_carrier_disjUnion.2 (.inr ⟨u, hu, rfl⟩)), tagPoint_right]

end Bijection

end FramedPoints

namespace FramedSurface

variable {S S' T T' U : FramedSurface}

/-- The tag by `0` is a framed map into a union. -/
theorem isFramedMap_surfaceTag_left (S T : FramedSurface) :
    IsFramedMap (surfaceTag 0) S (S.disjUnion T) := by
  refine ⟨fun p hp ↦ (surfaceTag_mem_disjUnion_left S T).2 hp, (contDiff_surfaceTag 0).contDiffOn,
    fun p hp i ↦ ?_⟩
  rw [fderivWithin_apply_of_mem_span (hasFDerivAt_surfaceTag 0 p).hasFDerivWithinAt
    ((S.isTangentFrame p hp).2.2 i), frame_disjUnion_left]

/-- The tag by `1` is a framed map into a union. -/
theorem isFramedMap_surfaceTag_right (S T : FramedSurface) :
    IsFramedMap (surfaceTag 1) T (S.disjUnion T) := by
  refine ⟨fun p hp ↦ (surfaceTag_mem_disjUnion_right S T).2 hp, (contDiff_surfaceTag 1).contDiffOn,
    fun p hp i ↦ ?_⟩
  rw [fderivWithin_apply_of_mem_span (hasFDerivAt_surfaceTag 1 p).hasFDerivWithinAt
    ((T.isTangentFrame p hp).2.2 i), frame_disjUnion_right]

/-- A map out of a union is framed when it is framed on each summand. -/
theorem IsFramedMap.of_surfaceTag {F : SurfaceSpace → SurfaceSpace}
    (hS : IsFramedMap (F ∘ surfaceTag 0) S U) (hT : IsFramedMap (F ∘ surfaceTag 1) T U) :
    IsFramedMap F (S.disjUnion T) U := by
  set A := (S.disjUnion T).carrier
  have hsm : ∀ {b : ℝ} {V : Set ℝ} {R : FramedSurface}, IsOpen V → b ∈ V →
      (∀ q, firstCoord q.2.2 ∈ V → q ∈ A → ∃ p ∈ R.carrier, surfaceTag b p = q) →
      ContDiffOn ℝ ∞ (F ∘ surfaceTag b) R.carrier →
      ∀ p, surfaceTag b p ∈ A → ContDiffWithinAt ℝ ∞ F A (surfaceTag b p) := by
    intro b V R hV hb hA hF p hp
    set W := {q : SurfaceSpace | firstCoord q.2.2 ∈ V}
    have hpW : surfaceTag b p ∈ W := by simpa [W, surfaceTag, firstCoord_pointTag] using hb
    have hW : W ∈ 𝓝 (surfaceTag b p) :=
      (hV.preimage (firstCoord.continuous.comp (continuous_snd.comp continuous_snd))).mem_nhds hpW
    have hG : ContDiffOn ℝ ∞ ((F ∘ surfaceTag b) ∘ surfaceUntag) (A ∩ W) :=
      hF.comp contDiff_surfaceUntag.contDiffOn fun q hq ↦ by
        obtain ⟨r, hr, rfl⟩ := hA q hq.2 hq.1
        rwa [surfaceUntag_surfaceTag]
    have he : ∀ q ∈ A ∩ W, F q = ((F ∘ surfaceTag b) ∘ surfaceUntag) q := fun q hq ↦ by
      obtain ⟨r, hr, rfl⟩ := hA q hq.2 hq.1
      simp [surfaceUntag_surfaceTag]
    exact (contDiffWithinAt_inter hW).1 ((hG.congr he) _ ⟨hp, hpW⟩)
  have hd : ContDiffOn ℝ ∞ F A := by
    rintro q hq
    rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact hsm (V := Iio (1 / 2)) isOpen_Iio (by norm_num)
        (fun r hr h ↦ (mem_disjUnionCarrier_of_lt S T hr).1 h) hS.contDiffOn p hq
    · exact hsm (V := Ioi (1 / 2)) isOpen_Ioi (by norm_num)
        (fun r hr h ↦ (mem_disjUnionCarrier_of_gt S T hr).1 h) hT.contDiffOn p hq
  refine ⟨?_, hd, ?_⟩
  · rintro q hq
    rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    exacts [hS.mapsTo hp, hT.mapsTo hp]
  rintro q hq i
  rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · have ht := isFramedMap_surfaceTag_left S T
    have e := hS.fderivWithin_frame hp i
    rw [fderivWithin_comp_apply ((hd _ hq).differentiableWithinAt (by simp))
      (ht.differentiableWithinAt hp) ht.mapsTo ((S.isTangentFrame p hp).2.2 i),
      ht.fderivWithin_frame hp] at e
    exact e
  · have ht := isFramedMap_surfaceTag_right S T
    have e := hT.fderivWithin_frame hp i
    rw [fderivWithin_comp_apply ((hd _ hq).differentiableWithinAt (by simp))
      (ht.differentiableWithinAt hp) ht.mapsTo ((T.isTangentFrame p hp).2.2 i),
      ht.fderivWithin_frame hp] at e
    exact e

/-- Positions of images on a union, from those on the two summands. -/
def tagPos (P Q : SurfaceSpace → Ambient) (q : SurfaceSpace) : Ambient :=
  tagPoint (fun u ↦ P (q.1, (q.2.1, u))) (fun u ↦ Q (q.1, (q.2.1, u))) q.2.2

/-- The union of two rules that do not see the height does not see it. -/
theorem tagPos_snd (P Q : ℝ × Ambient → Ambient) :
    tagPos (fun q ↦ P q.2) (fun q ↦ Q q.2) = fun q : SurfaceSpace ↦
      tagPoint (fun u ↦ P (q.2.1, u)) (fun u ↦ Q (q.2.1, u)) q.2.2 :=
  rfl

/-- On the first summand a union of maps over the plane is the first map. -/
theorem overPlane_tagPos_left (P Q : SurfaceSpace → Ambient) (p : SurfaceSpace) :
    overPlane (tagPos P Q) (surfaceTag 0 p) = surfaceTag 0 (overPlane P p) := by
  simp [overPlane, tagPos, surfaceTag, tagPoint_left]

/-- On the second summand a union of maps over the plane is the second map. -/
theorem overPlane_tagPos_right (P Q : SurfaceSpace → Ambient) (p : SurfaceSpace) :
    overPlane (tagPos P Q) (surfaceTag 1 p) = surfaceTag 1 (overPlane Q p) := by
  simp [overPlane, tagPos, surfaceTag, tagPoint_right]

/-- Framed maps over the plane give one on the unions. -/
theorem IsFramedMap.tagPos {P Q : SurfaceSpace → Ambient} (hP : IsFramedMap (overPlane P) S S')
    (hQ : IsFramedMap (overPlane Q) T T') :
    IsFramedMap (overPlane (FramedSurface.tagPos P Q)) (S.disjUnion T) (S'.disjUnion T') :=
  .of_surfaceTag
    (((isFramedMap_surfaceTag_left S' T').comp hP).congr fun p _ ↦ overPlane_tagPos_left P Q p)
    (((isFramedMap_surfaceTag_right S' T').comp hQ).congr fun p _ ↦ overPlane_tagPos_right P Q p)

/-- Maps over the plane inverse on each summand are inverse on the union. -/
theorem leftInvOn_tagPos {P Q P' Q' : SurfaceSpace → Ambient}
    (hP : LeftInvOn (overPlane P') (overPlane P) S.carrier)
    (hQ : LeftInvOn (overPlane Q') (overPlane Q) T.carrier) :
    LeftInvOn (overPlane (tagPos P' Q')) (overPlane (tagPos P Q)) (S.disjUnion T).carrier := by
  intro q hq
  rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
  · rw [overPlane_tagPos_left, overPlane_tagPos_left, hP hp]
  · rw [overPlane_tagPos_right, overPlane_tagPos_right, hQ hp]

/-- The disjoint union of two framed isomorphisms over the plane. -/
def PlaneMap.disjUnion (P : PlaneMap S S') (Q : PlaneMap T T') :
    PlaneMap (S.disjUnion T) (S'.disjUnion T') where
  pos := tagPos P.pos Q.pos
  posInv := tagPos P.posInv Q.posInv
  isFramedMap := P.isFramedMap.tagPos Q.isFramedMap
  isFramedMap_inv := P.isFramedMap_inv.tagPos Q.isFramedMap_inv
  left_inv := leftInvOn_tagPos P.left_inv Q.left_inv
  right_inv := leftInvOn_tagPos P.right_inv Q.right_inv

end FramedSurface

open FramedSurface FramedPoints

variable {X X' Y Y' Z Z' W W' : FramedPoints}
  {e : X.Bijection X'} {e' : Y.Bijection Y'} {f : Z.Bijection Z'} {f' : W.Bijection W'}

namespace FramedBordism.Relabelling

variable {M : FramedBordism X Y} {M' : FramedBordism X' Y'} {A : FramedBordism Z W}
  {A' : FramedBordism Z' W'}

/-- The surface of a union of bordisms is the union of their surfaces. -/
theorem toSurface_disjUnion (M : FramedBordism X Y) (A : FramedBordism Z W) :
    (M.disjUnion A).toSurface = M.toSurface.disjUnion A.toSurface :=
  rfl

/-- Near the two ends a union of relabellings is the union of the bijections. -/
theorem exists_collar_disjUnion (r : Relabelling e e' M M') (s : Relabelling f f' A A') :
    ∃ δ > 0, ∀ q ∈ (M.disjUnion A).toSurface.carrier,
      (q.2.1 < δ → tagPoint (fun u ↦ r.pos (q.2.1, u)) (fun u ↦ s.pos (q.2.1, u)) q.2.2 =
          (e.disjUnion f).toFun q.2.2) ∧
      ((M.disjUnion A).length - δ < q.2.1 →
        tagPoint (fun u ↦ r.pos (q.2.1, u)) (fun u ↦ s.pos (q.2.1, u)) q.2.2 =
          (e'.disjUnion f').toFun q.2.2) := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := r.exists_collar
  obtain ⟨δ₂, hδ₂, h₂⟩ := s.exists_collar
  obtain ⟨δ₃, hδ₃, hX, hY⟩ := M.exists_collar
  obtain ⟨δ₄, hδ₄, hZ, hW⟩ := A.exists_collar
  refine ⟨min (min δ₁ δ₂) (min δ₃ δ₄), lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄),
    fun q hq ↦ ?_⟩
  have hle : min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ₁ ∧ min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ₂ ∧
      min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ₃ ∧ min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ₄ :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hlen : M.length ≤ (M.disjUnion A).length ∧ A.length ≤ (M.disjUnion A).length :=
    ⟨le_max_left _ _, le_max_right _ _⟩
  rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
    simp only [surfaceTag, tagPoint_left, tagPoint_right]
  · refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · rw [Bijection.toFun_disjUnion_left e f ((hX p (ht.trans_le hle.2.2.1)).1.1 hp),
        ← (h₁ p hp).1 (ht.trans_le hle.1)]
    · rw [Bijection.toFun_disjUnion_left e' f'
          ((hY p (show M.length - δ₃ < p.2.1 by linarith)).1.1 hp),
        ← (h₁ p hp).2 (by linarith)]
  · refine ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩
    · rw [Bijection.toFun_disjUnion_right e f ((hZ p (ht.trans_le hle.2.2.2)).1.1 hp),
        ← (h₂ p hp).1 (ht.trans_le hle.2.1)]
    · rw [Bijection.toFun_disjUnion_right e' f'
          ((hW p (show A.length - δ₄ < p.2.1 by linarith)).1.1 hp),
        ← (h₂ p hp).2 (by linarith)]

/-- The disjoint union of two relabellings. -/
protected def disjUnion (r : Relabelling e e' M M') (s : Relabelling f f' A A') :
    Relabelling (e.disjUnion f) (e'.disjUnion f') (M.disjUnion A) (M'.disjUnion A') where
  pos x := tagPoint (fun u ↦ r.pos (x.1, u)) (fun u ↦ s.pos (x.1, u)) x.2
  posInv x := tagPoint (fun u ↦ r.posInv (x.1, u)) (fun u ↦ s.posInv (x.1, u)) x.2
  isFramedMap := by
    simpa only [tagPos_snd, toSurface_disjUnion] using r.isFramedMap.tagPos s.isFramedMap
  isFramedMap_inv := by
    simpa only [tagPos_snd, toSurface_disjUnion] using r.isFramedMap_inv.tagPos s.isFramedMap_inv
  left_inv := by
    simpa only [tagPos_snd, toSurface_disjUnion] using leftInvOn_tagPos r.left_inv s.left_inv
  right_inv := by
    simpa only [tagPos_snd, toSurface_disjUnion] using leftInvOn_tagPos r.right_inv s.right_inv
  length_eq := congrArg₂ max r.length_eq s.length_eq
  exists_collar := exists_collar_disjUnion r s

/-- A union of relabellings on the first summand. -/
theorem toFun_disjUnion_left (r : Relabelling e e' M M') (s : Relabelling f f' A A')
    (p : SurfaceSpace) : (r.disjUnion s).toFun (surfaceTag 0 p) = surfaceTag 0 (r.toFun p) :=
  overPlane_tagPos_left (fun q ↦ r.pos q.2) (fun q ↦ s.pos q.2) p

/-- A union of relabellings on the second summand. -/
theorem toFun_disjUnion_right (r : Relabelling e e' M M') (s : Relabelling f f' A A')
    (p : SurfaceSpace) : (r.disjUnion s).toFun (surfaceTag 1 p) = surfaceTag 1 (s.toFun p) :=
  overPlane_tagPos_right (fun q ↦ r.pos q.2) (fun q ↦ s.pos q.2) p

end FramedBordism.Relabelling

namespace FramedTwoBordism

open FramedBordism (Relabelling)

variable {M N : FramedBordism X Y} {M' N' : FramedBordism X' Y'} {A B : FramedBordism Z W}
  {A' B' : FramedBordism Z' W'}

/-- Transfers of two 2-bordisms give a transfer of their disjoint union. -/
theorem IsTransfer.disjUnion {r : Relabelling e e' M M'} {r' : Relabelling e e' N N'}
    {s : Relabelling f f' A A'} {s' : Relabelling f f' B B'} {S : FramedTwoBordism M N}
    {T : FramedTwoBordism M' N'} {U : FramedTwoBordism A B} {V : FramedTwoBordism A' B'}
    (h : IsTransfer r r' S T) (h' : IsTransfer s s' U V) :
    IsTransfer (r.disjUnion s) (r'.disjUnion s') (S.disjUnion U) (T.disjUnion V) := by
  obtain ⟨P, R₁, δ₁, hδ₁, hP⟩ := h
  obtain ⟨Q, R₂, δ₂, hδ₂, hQ⟩ := h'
  obtain ⟨δ₃, hδ₃, hX⟩ := S.exists_left
  obtain ⟨δ₄, hδ₄, hZ⟩ := U.exists_left
  obtain ⟨R₃, hY⟩ := S.exists_right
  obtain ⟨R₄, hW⟩ := U.exists_right
  set R := max (max R₁ R₂) (max R₃ R₄)
  have hR : R₁ ≤ R ∧ R₂ ≤ R ∧ R₃ ≤ R ∧ R₄ ≤ R :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      (le_max_left _ _).trans (le_max_right _ _), (le_max_right _ _).trans (le_max_right _ _)⟩
  refine ⟨P.disjUnion Q, R, min (min δ₁ δ₂) (min δ₃ δ₄),
    lt_min (lt_min hδ₁ hδ₂) (lt_min hδ₃ hδ₄), fun q hq ↦ ?_⟩
  have hle : min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ₁ ∧ min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ₂ ∧
      min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ₃ ∧ min (min δ₁ δ₂) (min δ₃ δ₄) ≤ δ₄ :=
    ⟨(min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  rcases (mem_disjUnion _ _).1 hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩ <;>
    simp only [PlaneMap.disjUnion, Relabelling.disjUnion, tagPos, surfaceTag, tagPoint_left,
      tagPoint_right]
  · refine ⟨fun ht ↦ ?_, fun ht ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_⟩
    · rw [Bijection.toFun_disjUnion_left e f ((hX p (ht.trans_le hle.2.2.1)).1.1 hp),
        ← (hP p hp).1 (ht.trans_le hle.1)]
    · rw [Bijection.toFun_disjUnion_left e' f'
          ((hY p (show R₃ < p.2.1 by linarith)).1.1 hp),
        ← (hP p hp).2.1 (by linarith)]
    · rw [← (hP p hp).2.2.1 (by linarith)]
    · rw [← (hP p hp).2.2.2 (by linarith)]
  · refine ⟨fun ht ↦ ?_, fun ht ↦ ?_, fun hs ↦ ?_, fun hs ↦ ?_⟩
    · rw [Bijection.toFun_disjUnion_right e f ((hZ p (ht.trans_le hle.2.2.2)).1.1 hp),
        ← (hQ p hp).1 (ht.trans_le hle.2.1)]
    · rw [Bijection.toFun_disjUnion_right e' f'
          ((hW p (show R₄ < p.2.1 by linarith)).1.1 hp),
        ← (hQ p hp).2.1 (by linarith)]
    · rw [← (hQ p hp).2.2.1 (by linarith)]
    · rw [← (hQ p hp).2.2.2 (by linarith)]

end FramedTwoBordism

end CobordismLow
