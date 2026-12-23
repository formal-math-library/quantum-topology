import Canon.Lemmas.CobordismLow.FramedMap

/-!
# Relabellings of framed points and bordisms, and transfers of framed 2-bordisms

A bijection of framed points keeps the bases. A relabelling of framed 1-bordisms of one length
moves each point in position alone, keeping its height and time, carries one framing exactly to
the other and is given by bijections of points near the two ends. A framed 2-bordism is
transferred along relabellings of its source and its target, with the same bijections at the
ends, to one onto which it is carried in the same manner, by a map which is the first relabelling
far below, the second far above, and the bijections at the two sides.

## Main definitions

* `CobordismLow.FramedPoints.Bijection X Y`: bijections of framed points.
* `CobordismLow.FramedSurface.PlaneMap S T`: framed isomorphisms over the plane.
* `CobordismLow.FramedBordism.Relabelling e e' M N`: relabellings over two bijections.
* `CobordismLow.FramedTwoBordism.IsTransfer r r' S T`: transfers along relabellings.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace CobordismLow

/-- A bijection of the points of two framed 0-manifolds that keeps the bases.

See more: standard textbooks
Convention: bases at different points are compared in the one plane of heights and times. -/
structure FramedPoints.Bijection (X Y : FramedPoints) where
  /-- The bijection of the points. -/
  toEquiv : X.carrier ≃ Y.carrier
  frame_toEquiv : ∀ x, Y.frame (toEquiv x) = X.frame x

namespace FramedPoints.Bijection

variable {X Y Z : FramedPoints}

/-- Bijections with the same values at all points are equal. -/
@[ext]
theorem ext {e e' : X.Bijection Y} (h : ∀ x, e.toEquiv x = e'.toEquiv x) : e = e' := by
  obtain ⟨f, hf⟩ := e
  obtain ⟨f', hf'⟩ := e'
  obtain rfl : f = f' := Equiv.ext h
  rfl

/-- The identity. -/
protected def refl (X : FramedPoints) : X.Bijection X :=
  ⟨Equiv.refl _, fun _ ↦ rfl⟩

/-- The inverse. -/
protected def symm (e : X.Bijection Y) : Y.Bijection X :=
  ⟨e.toEquiv.symm, fun y ↦ by
    conv_rhs => rw [← e.toEquiv.apply_symm_apply y]
    exact (e.frame_toEquiv _).symm⟩

/-- The composite: first `e`, then `e'`. -/
protected def trans (e : X.Bijection Y) (e' : Y.Bijection Z) : X.Bijection Z :=
  ⟨e.toEquiv.trans e'.toEquiv, fun x ↦ (e'.frame_toEquiv _).trans (e.frame_toEquiv x)⟩

open scoped Classical in
/-- The bijection as a map of positions, the identity away from the points. -/
def toFun (e : X.Bijection Y) (u : Ambient) : Ambient :=
  if h : u ∈ X.carrier then e.toEquiv ⟨u, h⟩ else u

/-- The value at a point. -/
theorem toFun_of_mem (e : X.Bijection Y) {u : Ambient} (h : u ∈ X.carrier) :
    e.toFun u = e.toEquiv ⟨u, h⟩ :=
  dif_pos h

/-- Points go to points. -/
theorem mapsTo_toFun (e : X.Bijection Y) : MapsTo e.toFun X.carrier Y.carrier := fun u hu ↦ by
  rw [e.toFun_of_mem hu]
  exact (e.toEquiv _).2

/-- The bases are kept. -/
theorem frame_toFun (e : X.Bijection Y) {u : Ambient} (h : u ∈ X.carrier) :
    Y.frame (e.toFun u) = X.frame u := by
  rw [e.toFun_of_mem h]
  exact e.frame_toEquiv ⟨u, h⟩

/-- The identity moves nothing. -/
theorem toFun_refl (u : Ambient) : (Bijection.refl X).toFun u = u := by
  by_cases h : u ∈ X.carrier
  · rw [toFun_of_mem _ h]
    rfl
  · exact dif_neg h

/-- The values of a composite. -/
theorem toFun_trans (e : X.Bijection Y) (e' : Y.Bijection Z) {u : Ambient} (h : u ∈ X.carrier) :
    (e.trans e').toFun u = e'.toFun (e.toFun u) := by
  rw [toFun_of_mem _ h, e.toFun_of_mem h, e'.toFun_of_mem (e.toEquiv ⟨u, h⟩).2]
  rfl

/-- The inverse undoes the bijection. -/
theorem symm_toFun_toFun (e : X.Bijection Y) {u : Ambient} (h : u ∈ X.carrier) :
    e.symm.toFun (e.toFun u) = u := by
  rw [e.toFun_of_mem h, toFun_of_mem _ (e.toEquiv ⟨u, h⟩).2]
  exact congrArg Subtype.val (e.toEquiv.symm_apply_apply _)

/-- The bijection undoes its inverse. -/
theorem toFun_symm_toFun (e : X.Bijection Y) {u : Ambient} (h : u ∈ Y.carrier) :
    e.toFun (e.symm.toFun u) = u := by
  have h' := e.symm.symm_toFun_toFun h
  rwa [show e.symm.symm = e from ext fun _ ↦ rfl] at h'

/-- Bijections with the same maps of positions are equal. -/
theorem ext_toFun {e e' : X.Bijection Y} (h : EqOn e.toFun e'.toFun X.carrier) : e = e' :=
  ext fun x ↦ Subtype.ext (by simpa [toFun_of_mem _ x.2] using h x.2)

end FramedPoints.Bijection

namespace FramedSurface

/-- The map moving each point to the position `P` gives it, keeping height and time. -/
def overPlane (P : SurfaceSpace → Ambient) (q : SurfaceSpace) : SurfaceSpace :=
  (q.1, (q.2.1, P q))

/-- A framed isomorphism over the plane of heights and times: mutually inverse framed maps that
move positions alone.

See more: standard textbooks
Convention: an isomorphism over the plane commutes with the projection to heights and times and preserves the framings exactly; as usual for smooth maps of subsets, it is given by extensions to the whole space, whose values off the surfaces play no part. -/
structure PlaneMap (S T : FramedSurface) where
  /-- The positions of the images. -/
  pos : SurfaceSpace → Ambient
  /-- The positions of the preimages. -/
  posInv : SurfaceSpace → Ambient
  isFramedMap : IsFramedMap (overPlane pos) S T
  isFramedMap_inv : IsFramedMap (overPlane posInv) T S
  left_inv : LeftInvOn (overPlane posInv) (overPlane pos) S.carrier
  right_inv : LeftInvOn (overPlane pos) (overPlane posInv) T.carrier

/-- The map. -/
def PlaneMap.toFun {S T : FramedSurface} (P : PlaneMap S T) : SurfaceSpace → SurfaceSpace :=
  overPlane P.pos

/-- The inverse map. -/
def PlaneMap.invFun {S T : FramedSurface} (P : PlaneMap S T) : SurfaceSpace → SurfaceSpace :=
  overPlane P.posInv

end FramedSurface

open FramedSurface

variable {X X' Y Y' : FramedPoints}

/-- A relabelling of framed 1-bordisms of equal lengths over bijections of their sources and of
their targets: mutually inverse framed maps of the surfaces which keep height and time, move the
position by a rule that does not see the height, and are the bijections near the two ends.

See more: standard textbooks
Convention: a relabelling lies over the axis of times of one length: it commutes with the projection to heights and times and with translations in height, and equals the given bijections on the two end collars; it is given by extensions to all times and positions, whose values off the bordisms play no part. -/
structure FramedBordism.Relabelling (e : X.Bijection X') (e' : Y.Bijection Y')
    (M : FramedBordism X Y) (N : FramedBordism X' Y') where
  /-- The position of the image of a point of given time and position. -/
  pos : ℝ × Ambient → Ambient
  /-- The position of the preimage. -/
  posInv : ℝ × Ambient → Ambient
  isFramedMap : IsFramedMap (overPlane fun q ↦ pos q.2) M.toSurface N.toSurface
  isFramedMap_inv : IsFramedMap (overPlane fun q ↦ posInv q.2) N.toSurface M.toSurface
  left_inv : LeftInvOn (overPlane fun q ↦ posInv q.2) (overPlane fun q ↦ pos q.2)
    M.toSurface.carrier
  right_inv : LeftInvOn (overPlane fun q ↦ pos q.2) (overPlane fun q ↦ posInv q.2)
    N.toSurface.carrier
  length_eq : M.length = N.length
  exists_collar : ∃ δ > 0, ∀ q ∈ M.toSurface.carrier,
    (q.2.1 < δ → pos q.2 = e.toFun q.2.2) ∧ (M.length - δ < q.2.1 → pos q.2 = e'.toFun q.2.2)

namespace FramedBordism.Relabelling

variable {e : X.Bijection X'} {e' : Y.Bijection Y'} {M : FramedBordism X Y}
  {N : FramedBordism X' Y'}

/-- The map of a relabelling. -/
def toFun (r : Relabelling e e' M N) : SurfaceSpace → SurfaceSpace :=
  overPlane fun q ↦ r.pos q.2

/-- A relabelling as an isomorphism over the plane. -/
def toPlaneMap (r : Relabelling e e' M N) : PlaneMap M.toSurface N.toSurface where
  pos q := r.pos q.2
  posInv q := r.posInv q.2
  isFramedMap := r.isFramedMap
  isFramedMap_inv := r.isFramedMap_inv
  left_inv := r.left_inv
  right_inv := r.right_inv

end FramedBordism.Relabelling

/-- `T` is the transfer of `S` along the relabellings `r` of its source and `r'` of its target:
a framed isomorphism over the plane carries `S` onto `T` and is `r` far below, `r'` far above,
the bijection of the sources at early and that of the targets at late times. So `T` is `S` with
the identifications of its boundary composed with these relabellings.

See more: standard textbooks
Convention: transfers keep height and time and preserve the framing exactly; `S` is carried onto `T` by a framed isomorphism over the plane that is the given relabellings and bijections on the four collars. -/
def FramedTwoBordism.IsTransfer {e : X.Bijection X'} {e' : Y.Bijection Y'}
    {M N : FramedBordism X Y} {M' N' : FramedBordism X' Y'}
    (r : FramedBordism.Relabelling e e' M M') (r' : FramedBordism.Relabelling e e' N N')
    (S : FramedTwoBordism M N) (T : FramedTwoBordism M' N') : Prop :=
  ∃ P : PlaneMap S.toSurface T.toSurface, ∃ R, ∃ δ > 0, ∀ q ∈ S.toSurface.carrier,
    (q.2.1 < δ → P.pos q = e.toFun q.2.2) ∧ (R < q.2.1 → P.pos q = e'.toFun q.2.2) ∧
      (q.1 < -R → P.pos q = r.pos q.2) ∧ (R < q.1 → P.pos q = r'.pos q.2)

end CobordismLow
