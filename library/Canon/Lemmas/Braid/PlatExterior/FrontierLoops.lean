/-
The loops of the boundary of the exterior of the trivial plat.
-/
import Canon.Lemmas.Braid.PlatExterior.SliceLoops
import Canon.Lemmas.FundamentalGroup.ConjLoop
import Canon.Lemmas.FundamentalGroup.FramedCover

/-!
# The boundary of the exterior of the trivial plat

The boundary of the product of the slice and the interval `[-2, 2]` consists of the bottom, the
top, the walls and the tubes.  Its loops come from the bottom, from the top, carried down along
the wall below the base point, and from the seams: up a tube and down the wall.

## Main definitions

* `Braid.PlatExterior.bottomLoop`, `Braid.PlatExterior.topLoop`: the loops of the two faces.
* `Braid.PlatExterior.seamLoop`: the seams.
* `Braid.PlatExterior.windingHom`: how often a loop runs up each tube.

## Main results

* `Braid.PlatExterior.mem_frontier_solid_iff`: the boundary.
* `Braid.PlatExterior.isPathConnected_frontier_solid`: it is path connected.
* `Braid.PlatExterior.topLoop_sliceMeridian`: a top meridian is conjugate to the bottom one by
  the seam of its tube.
* `Braid.PlatExterior.closure_bottomLoop_seamLoop`: the bottom meridians and the seams generate.
-/

noncomputable section

open Set Topology unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)
open FramedCover (between between_mul between_self between_trans)

namespace Braid

namespace PlatExterior

open Straighten

/-! ### Classes of paths under maps -/

/-- The image of a composite of classes of paths. -/
theorem quotient_map_trans {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b c : X}
    (P : Quotient a b) (Q : Quotient b c) (f : C(X, Y)) :
    (P.trans Q).map f = (P.map f).trans (Q.map f) := by
  induction P using Path.Homotopic.Quotient.ind with | mk P => ?_
  induction Q using Path.Homotopic.Quotient.ind with | mk Q => ?_
  exact congrArg mk (Path.map_trans P Q f.continuous)

/-- The image of a reversed class of paths. -/
theorem quotient_map_symm {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b : X}
    (P : Quotient a b) (f : C(X, Y)) : P.symm.map f = (P.map f).symm := by
  induction P using Path.Homotopic.Quotient.ind with | mk P => ?_
  exact congrArg mk (Path.ext rfl)

/-- The loop at `y` that is the image of a class of paths between two points sent to `y`. -/
def valueAt {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {y : Y}
    {a b : X} (ha : f a = y) (hb : f b = y) (P : Quotient a b) : FundamentalGroup Y y :=
  FundamentalGroup.fromPath ((P.map f).cast ha.symm hb.symm)

section valueAt

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {y : Y}
  {a b c : X}

/-- The value at the base point of a composite path is the product of the values, last path
first. -/
theorem valueAt_trans (ha : f a = y) (hb : f b = y) (hc : f c = y) (P : Quotient a b)
    (Q : Quotient b c) :
    valueAt f ha hc (P.trans Q) = valueAt f hb hc Q * valueAt f ha hb P := by
  induction P using Path.Homotopic.Quotient.ind with | mk P => ?_
  induction Q using Path.Homotopic.Quotient.ind with | mk Q => ?_
  show mk (((P.trans Q).map f.continuous).cast ha.symm hc.symm) =
    mk (((P.map f.continuous).cast ha.symm hb.symm).trans
      ((Q.map f.continuous).cast hb.symm hc.symm))
  rw [Path.map_trans, Path.cast_trans]

/-- The value of a reversed path is the inverse value. -/
theorem valueAt_symm (ha : f a = y) (hb : f b = y) (P : Quotient a b) :
    valueAt f hb ha P.symm = (valueAt f ha hb P)⁻¹ := by
  induction P using Path.Homotopic.Quotient.ind with | mk P => ?_
  exact congrArg mk (Path.ext rfl)

/-- A path sent into the base point has trivial value. -/
theorem valueAt_mk_eq_one (ha : f a = y) (hb : f b = y) (P : Path a b) (h : ∀ t, f (P t) = y) :
    valueAt f ha hb (mk P) = 1 :=
  congrArg mk (Path.ext (funext h) :
    (P.map f.continuous).cast ha.symm hb.symm = Path.refl y)

/-- A path from a space sent into the base point has trivial value. -/
theorem valueAt_map_eq_one {W : Type*} [TopologicalSpace W] (j : C(W, X)) (h : ∀ w, f (j w) = y)
    {u v : W} (P : Quotient u v) : valueAt f (h u) (h v) (P.map j) = 1 := by
  induction P using Path.Homotopic.Quotient.ind with | mk P => ?_
  exact valueAt_mk_eq_one f (h u) (h v) (P.map j.continuous) fun t => h _

/-- The map induced on the fundamental group is the value of the loop. -/
theorem mapOfEq_eq_valueAt (ha : f a = y) (g : FundamentalGroup X a) :
    FundamentalGroup.mapOfEq f ha g = valueAt f ha ha (FundamentalGroup.toPath g) :=
  FundamentalGroup.mapOfEq_apply f ha g

/-- The image of the loop between two paths is the quotient of their values. -/
theorem mapOfEq_between {x₀ : X} (h₀ : f x₀ = y) (ha : f a = y) (A B : Quotient x₀ a) :
    FundamentalGroup.mapOfEq f h₀ (between A B) =
      (valueAt f h₀ ha B)⁻¹ * valueAt f h₀ ha A := by
  rw [mapOfEq_eq_valueAt]
  show valueAt f h₀ h₀ (A.trans B.symm) = _
  rw [valueAt_trans f h₀ ha h₀, valueAt_symm]

end valueAt

variable {m : ℕ}

/-! ### The boundary and its parts -/

/-- The boundary of the exterior of the trivial plat: over the frontier of the slice, at the
bottom and at the top. -/
theorem mem_frontier_solid_iff {x : ℂ × ℝ} :
    x ∈ frontier (solid m) ↔ x.1 ∈ slice m ∧ x.2 ∈ Icc (-2 : ℝ) 2 ∧
      (x.1 ∈ frontier (slice m) ∨ x.2 = -2 ∨ x.2 = 2) := by
  rw [solid, frontier_prod_eq, (isClosed_slice m).closure_eq, closure_Icc,
    frontier_Icc (by norm_num : (-2 : ℝ) ≤ 2)]
  simp only [mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, by rcases h2 with h2 | h2 <;> rw [h2] <;> norm_num, Or.inr h2⟩
    · exact ⟨mem_slice_of_mem_frontier h1, h2, Or.inl h1⟩
  · rintro ⟨h1, h2, h3 | h3⟩
    · exact Or.inr ⟨h3, h2⟩
    · exact Or.inl ⟨h1, h3⟩

/-- The inclusion of the bottom. -/
def bottomFace (m : ℕ) : C(↥(slice m), ↥(frontier (solid m))) :=
  ⟨fun q => ⟨((q : ℂ), -2), mem_frontier_solid_iff.2
    ⟨q.2, by norm_num, Or.inr (Or.inl rfl)⟩⟩, by fun_prop⟩

/-- The inclusion of the top. -/
def topFace (m : ℕ) : C(↥(slice m), ↥(frontier (solid m))) :=
  ⟨fun q => ⟨((q : ℂ), 2), mem_frontier_solid_iff.2
    ⟨q.2, by norm_num, Or.inr (Or.inr rfl)⟩⟩, by fun_prop⟩

/-- The projection to the slice. -/
def projSlice (m : ℕ) : C(↥(frontier (solid m)), ↥(slice m)) :=
  ⟨fun x => ⟨x.1.1, (mem_frontier_solid_iff.1 x.2).1⟩, by fun_prop⟩

/-- The bottom face lies at level `-2`. -/
@[simp]
theorem coe_bottomFace (q : ↥(slice m)) :
    (bottomFace m q : ℂ × ℝ) = ((q : ℂ), -2) :=
  rfl

/-- The top face lies at level `2`. -/
@[simp]
theorem coe_topFace (q : ↥(slice m)) : (topFace m q : ℂ × ℝ) = ((q : ℂ), 2) :=
  rfl

/-- The projection to the slice forgets the height. -/
@[simp]
theorem coe_projSlice (x : ↥(frontier (solid m))) : (projSlice m x : ℂ) = x.1.1 :=
  rfl

/-- The vertical path over a frontier point of the slice, from the bottom to the top. -/
def vertical {q : ↥(slice m)} (hq : (q : ℂ) ∈ frontier (slice m)) :
    Path (bottomFace m q) (topFace m q) where
  toFun t := ⟨((q : ℂ), -2 + 4 * (t : ℝ)), mem_frontier_solid_iff.2
    ⟨q.2, ⟨by linarith [t.2.1], by linarith [t.2.2]⟩, Or.inl hq⟩⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (Prod.ext rfl (by simp))
  target' := Subtype.ext (Prod.ext rfl (by norm_num [coe_topFace]))

/-- The vertical path from the bottom up to a point which is not on the top. -/
def lowRiser {x : ↥(frontier (solid m))} (hx : x.1.2 ≠ 2) :
    Path (bottomFace m (projSlice m x)) x where
  toFun t := ⟨(x.1.1, -2 + (t : ℝ) * (x.1.2 + 2)), by
    obtain ⟨h1, h2, h3⟩ := mem_frontier_solid_iff.1 x.2
    refine mem_frontier_solid_iff.2
      ⟨h1, ⟨by nlinarith [t.2.1, h2.1], by nlinarith [t.2.2, h2.1, h2.2]⟩, ?_⟩
    rcases h3 with h3 | h3 | h3
    · exact Or.inl h3
    · exact Or.inr (Or.inl (by rw [h3]; ring))
    · exact absurd h3 hx⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (Prod.ext rfl (by simp))
  target' := Subtype.ext (Prod.ext rfl (by simp))

/-- The vertical path from the top down to a point which is not on the bottom. -/
def highRiser {x : ↥(frontier (solid m))} (hx : x.1.2 ≠ -2) :
    Path (topFace m (projSlice m x)) x where
  toFun t := ⟨(x.1.1, 2 + (t : ℝ) * (x.1.2 - 2)), by
    obtain ⟨h1, h2, h3⟩ := mem_frontier_solid_iff.1 x.2
    refine mem_frontier_solid_iff.2
      ⟨h1, ⟨by nlinarith [t.2.2, h2.1, h2.2], by nlinarith [t.2.1, h2.2]⟩, ?_⟩
    rcases h3 with h3 | h3 | h3
    · exact Or.inl h3
    · exact absurd h3 hx
    · exact Or.inr (Or.inr (by rw [h3]; ring))⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (Prod.ext rfl (by simp))
  target' := Subtype.ext (Prod.ext rfl (by simp))

/-- A vertical path moves along a path in the frontier of the slice. -/
theorem bottom_trans_vertical {q q' : ↥(slice m)} (d : Path q q')
    (hd : ∀ t, (d t : ℂ) ∈ frontier (slice m)) (hq : (q : ℂ) ∈ frontier (slice m))
    (hq' : (q' : ℂ) ∈ frontier (slice m)) :
    (mk (d.map (bottomFace m).continuous)).trans (mk (vertical hq')) =
      (mk (vertical hq)).trans (mk (d.map (topFace m).continuous)) := by
  let G : C(I × I, ↥(frontier (solid m))) :=
    ⟨fun z => ⟨((d z.1 : ℂ), -2 + 4 * (z.2 : ℝ)), mem_frontier_solid_iff.2
      ⟨(d z.1).2, ⟨by linarith [z.2.2.1], by linarith [z.2.2.2]⟩, Or.inl (hd z.1)⟩⟩,
      by fun_prop⟩
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  refine Path.Homotopic.Quotient.eq.2 (Path.Homotopic.of_square G _ _ _ _ (fun s => ?_)
    (fun s => ?_) (fun s => ?_) fun s => ?_) <;>
    refine Subtype.ext (Prod.ext ?_ ?_) <;>
    norm_num [G, vertical]

/-- Below the top a path is carried by the vertical paths to its projection at the bottom. -/
theorem lowRiser_trans {a b : ↥(frontier (solid m))} (p : Path a b) (hp : ∀ t, (p t).1.2 ≠ 2)
    (ha : a.1.2 ≠ 2) (hb : b.1.2 ≠ 2) :
    (mk (lowRiser ha)).trans (mk p) =
      ((mk p).map (projSlice m) |>.map (bottomFace m)).trans (mk (lowRiser hb)) := by
  let G : C(I × I, ↥(frontier (solid m))) :=
    ⟨fun z => ⟨((p z.1).1.1, -2 + (z.2 : ℝ) * ((p z.1).1.2 + 2)), (lowRiser (hp z.1) z.2).2⟩,
      by fun_prop⟩
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  refine (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.of_square G _ _ _ _ (fun s => ?_)
    (fun s => ?_) (fun s => ?_) fun s => ?_)).symm <;>
    refine Subtype.ext (Prod.ext ?_ ?_) <;>
    simp [G, lowRiser]

/-- Above the bottom a path is carried by the vertical paths to its projection at the top. -/
theorem highRiser_trans {a b : ↥(frontier (solid m))} (p : Path a b) (hp : ∀ t, (p t).1.2 ≠ -2)
    (ha : a.1.2 ≠ -2) (hb : b.1.2 ≠ -2) :
    (mk (highRiser ha)).trans (mk p) =
      ((mk p).map (projSlice m) |>.map (topFace m)).trans (mk (highRiser hb)) := by
  let G : C(I × I, ↥(frontier (solid m))) :=
    ⟨fun z => ⟨((p z.1).1.1, 2 + (z.2 : ℝ) * ((p z.1).1.2 - 2)), (highRiser (hp z.1) z.2).2⟩,
      by fun_prop⟩
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_map,
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans]
  refine (Path.Homotopic.Quotient.eq.2 (Path.Homotopic.of_square G _ _ _ _ (fun s => ?_)
    (fun s => ?_) (fun s => ?_) fun s => ?_)).symm <;>
    refine Subtype.ext (Prod.ext ?_ ?_) <;>
    simp [G, highRiser]

/-- The two vertical paths to a point between the faces make up the whole vertical path. -/
theorem lowRiser_trans_symm_highRiser {x : ↥(frontier (solid m))} (h2 : x.1.2 ≠ 2)
    (h2' : x.1.2 ≠ -2) (hq : (projSlice m x : ℂ) ∈ frontier (slice m)) :
    (mk (lowRiser h2)).trans (mk (highRiser h2')).symm = mk (vertical hq) := by
  have hz := (mem_frontier_solid_iff.1 x.2).2.1
  let G : C(I × I, ↥(frontier (solid m))) :=
    ⟨fun z => ⟨(x.1.1, -2 + (z.1 : ℝ) * ((1 - (z.2 : ℝ)) * (x.1.2 + 2) + (z.2 : ℝ) * 4)),
      mem_frontier_solid_iff.2 ⟨(projSlice m x).2, by
        obtain ⟨a1, a2⟩ := z.1.2
        obtain ⟨b1, b2⟩ := z.2.2
        have h : (1 - (z.2 : ℝ)) * (x.1.2 + 2) + (z.2 : ℝ) * 4 ∈ Icc (0 : ℝ) 4 :=
          ⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩
        exact ⟨by nlinarith [h.1], by nlinarith [h.1, h.2]⟩, Or.inl hq⟩⟩, by fun_prop⟩
  have e : ((lowRiser h2).trans (highRiser h2').symm).Homotopic
      ((Path.refl _).trans (vertical hq)) := by
    refine Path.Homotopic.of_square G _ _ _ _ (fun s => ?_) (fun s => ?_) (fun s => ?_)
      fun s => ?_ <;>
    refine Subtype.ext (Prod.ext ?_ ?_) <;>
    simp [G, vertical, lowRiser, highRiser] <;> ring
  rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq.2 e, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]

/-! ### The loops -/

/-- The path across the bottom to a frontier point of the slice, up, and back across the top. -/
def upClass {b q : ↥(slice m)} (c : Quotient b q) (hq : (q : ℂ) ∈ frontier (slice m)) :
    Quotient (bottomFace m b) (topFace m b) :=
  ((c.map (bottomFace m)).trans (mk (vertical hq))).trans (c.map (topFace m)).symm

/-- The point of the lower side below the base point, in the slice. -/
def sidePointSlice (hm : 1 ≤ m) : ↥(slice m) :=
  ⟨lowSidePoint m, mem_slice_of_mem_frontier (lowSidePoint_mem_frontier hm)⟩

/-- The point of the side below the base point is on the frontier of the slice. -/
theorem sidePointSlice_mem (hm : 1 ≤ m) : (sidePointSlice hm : ℂ) ∈ frontier (slice m) :=
  lowSidePoint_mem_frontier hm

/-- The lowest point of a circle is in the frontier. -/
theorem lowPointSlice_mem (a : Fin m) : (lowPointSlice a : ℂ) ∈ frontier (slice m) :=
  lowPoint_mem_frontier a

/-- The straight path from the base point down to the lower side. -/
def downPath (hm : 1 ≤ m) : Path (sliceBase hm) (sidePointSlice hm) :=
  lowPath (p := sliceBase hm) (q := sidePointSlice hm) base_im_le
    (show (lowSidePoint m).im ≤ _ by norm_num [lowSidePoint])

/-- The path from the base point at the bottom to that at the top along the wall below it. -/
def whisker (hm : 1 ≤ m) :
    Path (bottomFace m (sliceBase hm)) (topFace m (sliceBase hm)) :=
  (((downPath hm).map (bottomFace m).continuous).trans
    (vertical (sidePointSlice_mem hm))).trans
      ((downPath hm).map (topFace m).continuous).symm

/-- The whisker is the upward class of the path down to the side. -/
theorem mk_whisker (hm : 1 ≤ m) :
    mk (whisker hm) = upClass (mk (downPath hm)) (sidePointSlice_mem hm) :=
  rfl

/-- The path along the wall stays below the base point. -/
theorem whisker_re_im (hm : 1 ≤ m) (t : I) :
    (whisker hm t).1.1.re = (m : ℝ) - 1 / 4 ∧ (whisker hm t).1.1.im ∈ Icc (-3 : ℝ) (-2) := by
  have hc : ∀ t, ((downPath hm t : ↥(slice m)) : ℂ).re = (m : ℝ) - 1 / 4 ∧
      ((downPath hm t : ↥(slice m)) : ℂ).im ∈ Icc (-3 : ℝ) (-2) := fun t => by
    have h := coe_lowPath_apply (p := sliceBase hm) (q := sidePointSlice hm) base_im_le
      (show (lowSidePoint m).im ≤ _ by norm_num [lowSidePoint]) t
    rw [show ((downPath hm t : ↥(slice m)) : ℂ) = _ from h]
    obtain ⟨t0, t1⟩ := t.2
    simp only [sliceBase, sidePointSlice, lowSidePoint, base, Complex.add_re, Complex.add_im,
      Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, mem_Icc]
    exact ⟨by ring, by linarith, by linarith⟩
  let P : ↥(frontier (solid m)) → Prop := fun x =>
    x.1.1.re = (m : ℝ) - 1 / 4 ∧ x.1.1.im ∈ Icc (-3 : ℝ) (-2)
  show P (whisker hm t)
  refine Path.trans_mem (s := {x | P x}) (Path.trans_mem (fun t => hc t) fun t => ?_)
    (fun t => ?_) t
  · have h := hc 1
    rw [Path.target] at h
    exact h
  · exact hc (unitInterval.symm t)

/-- The loops of the bottom. -/
def bottomLoop (hm : 1 ≤ m) : FundamentalGroup ↥(slice m) (sliceBase hm) →*
    FundamentalGroup ↥(frontier (solid m)) (bottomFace m (sliceBase hm)) :=
  FundamentalGroup.map (bottomFace m) (sliceBase hm)

/-- A loop of the bottom is the image of the loop of the slice under the bottom face. -/
theorem toPath_bottomLoop (hm : 1 ≤ m) (g : FundamentalGroup ↥(slice m) (sliceBase hm)) :
    FundamentalGroup.toPath (bottomLoop hm g) =
      (FundamentalGroup.toPath g).map (bottomFace m) :=
  rfl

/-- The loops of the top, carried down along the wall. -/
def topLoop (hm : 1 ≤ m) : FundamentalGroup ↥(slice m) (sliceBase hm) →*
    FundamentalGroup ↥(frontier (solid m)) (bottomFace m (sliceBase hm)) where
  toFun g := between ((mk (whisker hm)).trans ((FundamentalGroup.toPath g).map (topFace m)))
    (mk (whisker hm))
  map_one' := by
    show between ((mk (whisker hm)).trans ((Path.Homotopic.Quotient.refl _).map (topFace m))) _ = 1
    rw [show (Path.Homotopic.Quotient.refl (sliceBase hm)).map (topFace m) =
      Path.Homotopic.Quotient.refl _ from congrArg mk (Path.ext rfl),
      Path.Homotopic.Quotient.trans_refl, between_self]
  map_mul' g h := by
    have e : (FundamentalGroup.toPath (g * h)).map (topFace m) =
        ((FundamentalGroup.toPath h).map (topFace m)).trans
          ((FundamentalGroup.toPath g).map (topFace m)) :=
      quotient_map_trans _ _ _
    rw [e, ← between_trans ((mk (whisker hm)).trans ((FundamentalGroup.toPath h).map (topFace m)))
      (mk (whisker hm)) ((FundamentalGroup.toPath g).map (topFace m)), between_mul,
      Path.Homotopic.Quotient.trans_assoc]

/-- A loop of the top is carried down along the whisker. -/
theorem topLoop_apply (hm : 1 ≤ m) (g : FundamentalGroup ↥(slice m) (sliceBase hm)) :
    topLoop hm g =
      between ((mk (whisker hm)).trans ((FundamentalGroup.toPath g).map (topFace m)))
        (mk (whisker hm)) :=
  rfl

/-- The loop up over a frontier point of the slice and down the wall. -/
def seamAt (hm : 1 ≤ m) {q : ↥(slice m)} (c : Quotient (sliceBase hm) q)
    (hq : (q : ℂ) ∈ frontier (slice m)) :
    FundamentalGroup ↥(frontier (solid m)) (bottomFace m (sliceBase hm)) :=
  between (upClass c hq) (mk (whisker hm))

/-- The seam of a tube. -/
def seamLoop (hm : 1 ≤ m) (a : Fin m) :
    FundamentalGroup ↥(frontier (solid m)) (bottomFace m (sliceBase hm)) :=
  seamAt hm (mk (approach a)) (lowPointSlice_mem a)

/-- The seam at the side point below the base point is trivial. -/
theorem seamAt_downPath (hm : 1 ≤ m) :
    seamAt hm (mk (downPath hm)) (sidePointSlice_mem hm) = 1 :=
  between_self _

/-- The loop over a frontier point changes along a path in the frontier by loops of the faces. -/
theorem seamAt_eq (hm : 1 ≤ m) {q q' : ↥(slice m)} (c : Quotient (sliceBase hm) q)
    (c' : Quotient (sliceBase hm) q') (hq : (q : ℂ) ∈ frontier (slice m))
    (hq' : (q' : ℂ) ∈ frontier (slice m)) (d : Path q q')
    (hd : ∀ t, (d t : ℂ) ∈ frontier (slice m)) :
    seamAt hm c' hq' = topLoop hm (between (c.trans (mk d)) c') * seamAt hm c hq *
      (bottomLoop hm (between (c.trans (mk d)) c'))⁻¹ := by
  set g : FundamentalGroup ↥(slice m) (sliceBase hm) := between (c.trans (mk d)) c' with hg
  have hD := bottom_trans_vertical d hd hq hq'
  rw [Path.Homotopic.Quotient.mk_map, Path.Homotopic.Quotient.mk_map] at hD
  have e : upClass c' hq' = (FundamentalGroup.toPath (bottomLoop hm g)⁻¹).trans
      ((upClass c hq).trans ((FundamentalGroup.toPath g).map (topFace m))) := by
    show _ = ((c.trans (mk d)).trans c'.symm |>.map (bottomFace m)).symm.trans
      ((upClass c hq).trans (((c.trans (mk d)).trans c'.symm).map (topFace m)))
    simp only [upClass, quotient_map_trans, quotient_map_symm, FramedCover.symm_trans_eq,
      FramedCover.symm_symm_eq, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans_trans]
    congr 1
    rw [← Path.Homotopic.Quotient.trans_assoc (mk (vertical hq)), ← hD,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans_trans]
  rw [seamAt, e, FramedCover.between_toPath_trans, topLoop_apply]
  refine congrArg (· * (bottomLoop hm g)⁻¹) ?_
  rw [seamAt, ← between_trans (upClass c hq) (mk (whisker hm))
    ((FundamentalGroup.toPath g).map (topFace m)), between_mul]

/-- A top meridian is conjugate to the bottom one by the seam of its tube. -/
theorem topLoop_sliceMeridian (hm : 1 ≤ m) (a : Fin m) :
    topLoop hm (sliceMeridian hm a) =
      seamLoop hm a * bottomLoop hm (sliceMeridian hm a) * (seamLoop hm a)⁻¹ := by
  have h := seamAt_eq hm (mk (approach a)) (mk (approach a)) (lowPointSlice_mem a)
    (lowPointSlice_mem a) (circleLoop a) fun t => mem_frontier_slice_iff.2
      ⟨(circleLoop a t).2, Or.inr (Or.inr (Or.inr (Or.inr ⟨a, by
        show ‖slotCircle a.val (1 / 8) t - (a.val : ℂ)‖ = 1 / 8
        rw [slotCircle_apply, sub_sub_cancel_left, norm_neg, norm_mul, norm_mul,
          Complex.norm_exp, Complex.norm_I, Complex.norm_real]
        norm_num⟩)))⟩
  have hg : between ((mk (approach a)).trans (mk (circleLoop a))) (mk (approach a)) =
      sliceMeridian hm a := rfl
  rw [hg] at h
  rw [seamLoop, eq_mul_inv_iff_mul_eq]
  exact (eq_mul_inv_iff_mul_eq.1 h).symm

/-! ### Generation -/

/-- The bottom meridians and the seams generate the fundamental group of the boundary. -/
theorem closure_bottomLoop_seamLoop (hm : 1 ≤ m) :
    Subgroup.closure (range (bottomLoop hm ∘ sliceMeridian hm) ∪ range (seamLoop hm)) = ⊤ := by
  set S := Subgroup.closure (range (bottomLoop hm ∘ sliceMeridian hm) ∪ range (seamLoop hm))
    with hS
  have hseam : ∀ a, seamLoop hm a ∈ S := fun a =>
    Subgroup.subset_closure (Or.inr ⟨a, rfl⟩)
  have hbot : ∀ g, bottomLoop hm g ∈ S := fun g => by
    have h : Subgroup.closure (range (sliceMeridian hm)) ≤ S.comap (bottomLoop hm) :=
      (Subgroup.closure_le _).2 (range_subset_iff.2 fun a =>
        Subgroup.subset_closure (Or.inl ⟨a, rfl⟩))
    rw [closure_range_sliceMeridian] at h
    exact h (Subgroup.mem_top g)
  have htop : ∀ g, topLoop hm g ∈ S := fun g => by
    have h : Subgroup.closure (range (sliceMeridian hm)) ≤ S.comap (topLoop hm) :=
      (Subgroup.closure_le _).2 (range_subset_iff.2 fun a => by
        show topLoop hm _ ∈ S
        rw [topLoop_sliceMeridian]
        exact S.mul_mem (S.mul_mem (hseam a) (hbot _)) (S.inv_mem (hseam a)))
    rw [closure_range_sliceMeridian] at h
    exact h (Subgroup.mem_top g)
  have hps : PathConnectedSpace ↥(slice m) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_slice hm)
  let C : ∀ q : ↥(slice m), Quotient (sliceBase hm) q := fun q =>
    mk (PathConnectedSpace.somePath _ q)
  -- the loops over frontier points
  have hat : ∀ (q : ↥(slice m)) (hq : (q : ℂ) ∈ frontier (slice m)),
      seamAt hm (C q) hq ∈ S := fun q hq => by
    have key : ∀ {q₀ : ↥(slice m)} (c₀ : Quotient (sliceBase hm) q₀)
        (hq₀ : (q₀ : ℂ) ∈ frontier (slice m)), seamAt hm c₀ hq₀ ∈ S →
          JoinedIn (frontier (slice m)) (q₀ : ℂ) q → seamAt hm (C q) hq ∈ S := by
      intro q₀ c₀ hq₀ h0 hj
      rw [seamAt_eq hm c₀ (C q) hq₀ hq
        (hj.somePath.subtypeMk fun t => mem_slice_of_mem_frontier (hj.somePath_mem t))
        hj.somePath_mem]
      exact S.mul_mem (S.mul_mem (htop _) h0) (S.inv_mem (hbot _))
    rcases exists_joinedIn_frontier_slice hm hq with hj | ⟨a, hj⟩
    · exact key (q₀ := sidePointSlice hm) _ (sidePointSlice_mem hm)
        (by rw [seamAt_downPath]; exact S.one_mem) hj
    · exact key (q₀ := lowPointSlice a) _ (lowPointSlice_mem a) (hseam a) hj
  -- the two open sets and the classes of paths to their points
  let W : Bool → Set ↥(frontier (solid m)) := fun i => {x | x.1.2 ≠ bif i then 2 else -2}
  let L : ∀ i x, x ∈ W i → Quotient (bottomFace m (sliceBase hm)) x := fun i =>
    match i with
    | true => fun x hx => ((C (projSlice m x)).map (bottomFace m)).trans (mk (lowRiser hx))
    | false => fun x hx =>
      ((mk (whisker hm)).trans ((C (projSlice m x)).map (topFace m))).trans (mk (highRiser hx))
  refine FramedCover.eq_top_of_pieces (W := W) (L := L)
    (fun i => isOpen_ne_fun (by fun_prop) continuous_const) (fun x => ?_) S ?_ ?_
  · by_cases h : x.1.2 = 2
    · exact ⟨false, by show x.1.2 ≠ -2; rw [h]; norm_num⟩
    · exact ⟨true, h⟩
  · rintro (_ | _) a b ha hb p hp
    · have e := highRiser_trans p (fun t => hp ⟨t, rfl⟩) ha hb
      show between ((((mk (whisker hm)).trans ((C _).map (topFace m))).trans
        (mk (highRiser ha))).trans (mk p)) _ ∈ S
      rw [Path.Homotopic.Quotient.trans_assoc, e, ← Path.Homotopic.Quotient.trans_assoc,
        between_trans]
      convert htop (between ((C (projSlice m a)).trans ((mk p).map (projSlice m)))
        (C (projSlice m b))) using 1
      rw [topLoop_apply]
      show _ = between ((mk (whisker hm)).trans
        ((((C (projSlice m a)).trans ((mk p).map (projSlice m))).trans
          (C (projSlice m b)).symm).map (topFace m))) _
      simp only [quotient_map_trans, quotient_map_symm, between,
        FramedCover.symm_trans_eq, Path.Homotopic.Quotient.trans_assoc]
    · have e := lowRiser_trans p (fun t => hp ⟨t, rfl⟩) ha hb
      show between ((((C _).map (bottomFace m)).trans
        (mk (lowRiser ha))).trans (mk p)) _ ∈ S
      rw [Path.Homotopic.Quotient.trans_assoc, e, ← Path.Homotopic.Quotient.trans_assoc,
        between_trans]
      convert hbot (between ((C (projSlice m a)).trans ((mk p).map (projSlice m)))
        (C (projSlice m b))) using 1
      show _ = (((C (projSlice m a)).trans ((mk p).map (projSlice m))).trans
          (C (projSlice m b)).symm).map (bottomFace m)
      simp only [quotient_map_trans, quotient_map_symm, between,
        Path.Homotopic.Quotient.trans_assoc]
  · have key : ∀ x (hl : x ∈ W true) (hr : x ∈ W false),
        between (L true x hl) (L false x hr) ∈ S := fun x hl hr => by
      have hq : (projSlice m x : ℂ) ∈ frontier (slice m) := by
        rcases (mem_frontier_solid_iff.1 x.2).2.2 with h | h | h
        · exact h
        · exact absurd h hr
        · exact absurd h hl
      convert hat (projSlice m x) hq using 1
      simp only [L, seamAt, upClass, between, FramedCover.symm_trans_eq,
        Path.Homotopic.Quotient.trans_assoc, ← lowRiser_trans_symm_highRiser hl hr hq]
    rintro (_ | _) (_ | _) x hi hj
    · rw [between_self]; exact S.one_mem
    · rw [← FramedCover.inv_between]; exact S.inv_mem (key x hj hi)
    · exact key x hi hj
    · rw [between_self]; exact S.one_mem

/-- The boundary is path connected. -/
theorem isPathConnected_frontier_solid (hm : 1 ≤ m) : IsPathConnected (frontier (solid m)) := by
  have : PathConnectedSpace ↥(slice m) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_slice hm)
  have h : ∀ x : ↥(frontier (solid m)), Joined (bottomFace m (sliceBase hm)) x := fun x => by
    have hC := PathConnectedSpace.somePath (sliceBase hm) (projSlice m x)
    by_cases hx : x.1.2 = 2
    · exact ⟨((whisker hm).trans (hC.map (topFace m).continuous)).trans
        (highRiser (by rw [hx]; norm_num))⟩
    · exact ⟨(hC.map (bottomFace m).continuous).trans (lowRiser hx)⟩
  refine isPathConnected_iff_pathConnectedSpace.2 ⟨⟨bottomFace m (sliceBase hm)⟩, fun x y => ?_⟩
  exact (h x).symm.trans (h y)

/-! ### The projection -/

/-- Followed by the projection the loops of the bottom are those of the slice. -/
theorem projSlice_bottomLoop (hm : 1 ≤ m) (g : FundamentalGroup ↥(slice m) (sliceBase hm)) :
    FundamentalGroup.map (projSlice m) _ (bottomLoop hm g) = g := by
  induction g using Path.Homotopic.Quotient.ind with | mk γ => ?_
  exact congrArg mk (Path.ext rfl)

/-- The projection takes the loop over a frontier point to the trivial class of paths. -/
theorem map_projSlice_upClass {b q : ↥(slice m)} (c : Quotient b q)
    (hq : (q : ℂ) ∈ frontier (slice m)) :
    (upClass c hq).map (projSlice m) = Path.Homotopic.Quotient.refl b := by
  have h1 : (c.map (bottomFace m)).map (projSlice m) = c := by
    induction c using Path.Homotopic.Quotient.ind with | mk γ => exact congrArg mk (Path.ext rfl)
  have h2 : (c.map (topFace m)).map (projSlice m) = c := by
    induction c using Path.Homotopic.Quotient.ind with | mk γ => exact congrArg mk (Path.ext rfl)
  have h3 : (mk (vertical hq)).map (projSlice m) = Path.Homotopic.Quotient.refl q :=
    congrArg mk (Path.ext rfl)
  show (((c.map (bottomFace m)).trans (mk (vertical hq))).trans
    (c.map (topFace m)).symm).map (projSlice m) = _
  rw [quotient_map_trans, quotient_map_trans, quotient_map_symm, h1, h2, h3]
  exact (congrArg (fun u => Path.Homotopic.Quotient.trans u c.symm)
    (Path.Homotopic.Quotient.trans_refl c)).trans (Path.Homotopic.Quotient.trans_symm c)

/-- Followed by the projection the loops over frontier points are trivial. -/
theorem projSlice_seamAt (hm : 1 ≤ m) {q : ↥(slice m)} (c : Quotient (sliceBase hm) q)
    (hq : (q : ℂ) ∈ frontier (slice m)) :
    FundamentalGroup.map (projSlice m) _ (seamAt hm c hq) = 1 := by
  rw [seamAt, FramedCover.map_between]
  refine (congrArg₂ between (map_projSlice_upClass c hq) ?_).trans (between_self _)
  rw [mk_whisker]
  exact map_projSlice_upClass _ _

/-! ### The winding along the tubes -/

/-- Once around the circle along the tube of a place, constant elsewhere. -/
def tubeCoord (a : Fin m) : C(↥(frontier (solid m)), Circle) where
  toFun x := if ‖x.1.1 - (a.val : ℂ)‖ ≤ 1 / 8
    then Circle.exp ((x.1.2 + 2) / 4 * (2 * Real.pi)) else 1
  continuous_toFun := by
    have hc : Continuous fun x : ↥(frontier (solid m)) =>
        Circle.exp ((x.1.2 + 2) / 4 * (2 * Real.pi)) := Circle.exp.continuous.comp (by fun_prop)
    refine continuous_if ?_ hc.continuousOn continuousOn_const
    intro x hx
    -- between the faces a point near the circle is on it
    by_cases hz : x.1.2 = -2 ∨ x.1.2 = 2
    · rcases hz with hz | hz <;> rw [hz] <;> norm_num [Circle.exp_two_pi]
    exfalso
    rw [not_or] at hz
    have hU : {y : ↥(frontier (solid m)) | y.1.2 ≠ -2 ∧ y.1.2 ≠ 2 ∧
        ‖y.1.1 - (a.val : ℂ)‖ < 1 / 4} ∈ 𝓝 x := by
      have e₁ : Continuous fun y : ↥(frontier (solid m)) => y.1.2 := by fun_prop
      have e₂ : Continuous fun y : ↥(frontier (solid m)) => ‖y.1.1 - (a.val : ℂ)‖ := by fun_prop
      refine IsOpen.mem_nhds ((isOpen_ne_fun e₁ continuous_const).inter
        ((isOpen_ne_fun e₁ continuous_const).inter
          (isOpen_lt e₂ continuous_const))) ⟨hz.1, hz.2, ?_⟩
      have hcl : IsClosed {y : ↥(frontier (solid m)) | ‖y.1.1 - (a.val : ℂ)‖ ≤ 1 / 8} :=
        isClosed_le (by fun_prop) continuous_const
      have h : ‖x.1.1 - (a.val : ℂ)‖ ≤ 1 / 8 :=
        hcl.closure_subset (frontier_subset_closure hx)
      linarith
    refine hx.2 (mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hU ?_))
    rintro y ⟨h1, h2, h3⟩
    rcases (mem_frontier_solid_iff.1 y.2).2.2 with h | h | h
    · exact (norm_sub_eq_of_mem_frontier a h h3).le
    · exact absurd h h1
    · exact absurd h h2

/-- The coordinate of a tube is the angle given by the height on that tube and `1` elsewhere. -/
theorem tubeCoord_apply (a : Fin m) (x : ↥(frontier (solid m))) :
    tubeCoord a x = if ‖x.1.1 - (a.val : ℂ)‖ ≤ 1 / 8
      then Circle.exp ((x.1.2 + 2) / 4 * (2 * Real.pi)) else 1 :=
  rfl

/-- The coordinate of a tube is `1` on the bottom. -/
theorem tubeCoord_bottomFace (a : Fin m) (q : ↥(slice m)) :
    tubeCoord a (bottomFace m q) = 1 := by
  rw [tubeCoord_apply]
  split_ifs <;> simp [bottomFace]

/-- The coordinate of a tube is `1` on the top. -/
theorem tubeCoord_topFace (a : Fin m) (q : ↥(slice m)) :
    tubeCoord a (topFace m q) = 1 := by
  rw [tubeCoord_apply]
  split_ifs
  · show Circle.exp (((2 : ℝ) + 2) / 4 * (2 * Real.pi)) = 1
    norm_num [Circle.exp_two_pi]
  · rfl

/-- How often a loop runs up each tube. -/
def windingHom (hm : 1 ≤ m) :
    FundamentalGroup ↥(frontier (solid m)) (bottomFace m (sliceBase hm)) →*
      Multiplicative (Fin m → ℤ) where
  toFun g := Multiplicative.ofAdd fun a => Multiplicative.toAdd
    (Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.mapOfEq (tubeCoord a) (tubeCoord_bottomFace a _) g))
  map_one' := by
    refine Multiplicative.toAdd.injective (funext fun a => ?_)
    show Multiplicative.toAdd (Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.mapOfEq (tubeCoord a) (tubeCoord_bottomFace a _) 1)) = 0
    rw [map_one, map_one, toAdd_one]
  map_mul' g h := by
    refine Multiplicative.toAdd.injective (funext fun a => ?_)
    show Multiplicative.toAdd (Circle.fundamentalGroupEquiv 1
      (FundamentalGroup.mapOfEq (tubeCoord a) (tubeCoord_bottomFace a _) (g * h))) = _ + _
    rw [map_mul, map_mul, toAdd_mul]
    rfl

/-- The winding of a loop along a tube is the degree of the coordinate of that tube on it. -/
theorem windingHom_apply (hm : 1 ≤ m)
    (g : FundamentalGroup ↥(frontier (solid m)) (bottomFace m (sliceBase hm))) (a : Fin m) :
    Multiplicative.toAdd (windingHom hm g) a = Multiplicative.toAdd
      (Circle.fundamentalGroupEquiv 1
        (FundamentalGroup.mapOfEq (tubeCoord a) (tubeCoord_bottomFace a _) g)) :=
  rfl

/-- The loops of the bottom do not wind. -/
theorem windingHom_bottomLoop (hm : 1 ≤ m) (g : FundamentalGroup ↥(slice m) (sliceBase hm)) :
    windingHom hm (bottomLoop hm g) = 1 := by
  refine Multiplicative.toAdd.injective (funext fun a => ?_)
  rw [windingHom_apply, mapOfEq_eq_valueAt, toPath_bottomLoop,
    valueAt_map_eq_one (tubeCoord a) (bottomFace m) (tubeCoord_bottomFace a), map_one]
  rfl

/-- The value of the coordinate of a tube on a loop over a frontier point. -/
theorem valueAt_upClass (a : Fin m) {b q : ↥(slice m)} (c : Quotient b q)
    (hq : (q : ℂ) ∈ frontier (slice m)) :
    valueAt (tubeCoord a) (tubeCoord_bottomFace a b) (tubeCoord_topFace a b) (upClass c hq) =
      valueAt (tubeCoord a) (tubeCoord_bottomFace a q) (tubeCoord_topFace a q)
        (mk (vertical hq)) := by
  rw [upClass, valueAt_trans _ _ (tubeCoord_topFace a q), valueAt_symm _ (tubeCoord_topFace a b),
    valueAt_trans _ _ (tubeCoord_bottomFace a q),
    valueAt_map_eq_one (tubeCoord a) (bottomFace m) (tubeCoord_bottomFace a),
    valueAt_map_eq_one (tubeCoord a) (topFace m) (tubeCoord_topFace a), inv_one, one_mul, mul_one]

/-- A vertical path off a tube does not wind around it. -/
theorem valueAt_vertical_of_far (a : Fin m) {q : ↥(slice m)}
    (hq : (q : ℂ) ∈ frontier (slice m)) (h : 1 / 8 < ‖(q : ℂ) - (a.val : ℂ)‖) :
    valueAt (tubeCoord a) (tubeCoord_bottomFace a q) (tubeCoord_topFace a q)
      (mk (vertical hq)) = 1 :=
  valueAt_mk_eq_one _ _ _ _ fun t => by
    rw [tubeCoord_apply]
    exact if_neg (not_le.2 h)

/-- The wall below the base point is off the tubes. -/
theorem valueAt_whisker (hm : 1 ≤ m) (a : Fin m) :
    valueAt (tubeCoord a) (tubeCoord_bottomFace a _) (tubeCoord_topFace a _)
      (mk (whisker hm)) = 1 := by
  rw [mk_whisker, valueAt_upClass]
  refine valueAt_vertical_of_far a _ (lt_of_lt_of_le ?_ (Complex.abs_im_le_norm _))
  norm_num [sidePointSlice, lowSidePoint]

/-- Each seam runs once up its tube. -/
theorem windingHom_seamLoop (hm : 1 ≤ m) (b : Fin m) :
    windingHom hm (seamLoop hm b) = Multiplicative.ofAdd (Pi.single b 1) := by
  refine Multiplicative.toAdd.injective (funext fun a => ?_)
  rw [windingHom_apply, seamLoop, seamAt, mapOfEq_between _ _ (tubeCoord_topFace a _),
    valueAt_upClass, valueAt_whisker, inv_one, one_mul, toAdd_ofAdd]
  rcases eq_or_ne b a with rfl | hba
  · rw [Pi.single_eq_same]
    refine (congrArg Multiplicative.toAdd ?_).trans (toAdd_ofAdd (1 : ℤ))
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff _
      ⟨fun t => (t : ℝ) * (2 * Real.pi), by fun_prop⟩ (fun t => ?_) 1).2 (by simp)
    show _ = tubeCoord b (vertical _ t)
    rw [tubeCoord_apply, if_pos (by
      show ‖lowPoint b.val - (b.val : ℂ)‖ ≤ 1 / 8
      rw [norm_lowPoint_sub])]
    refine congrArg Circle.exp ?_
    show (t : ℝ) * (2 * Real.pi) = (-2 + 4 * (t : ℝ) + 2) / 4 * (2 * Real.pi)
    ring
  · rw [Pi.single_eq_of_ne hba.symm, valueAt_vertical_of_far, map_one]
    · rfl
    show 1 / 8 < ‖lowPoint b.val - (a.val : ℂ)‖
    have h1 := one_le_norm_natCast_sub (Fin.val_ne_of_ne hba)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (b.val : ℂ) (lowPoint b.val) (a.val : ℂ)
    rw [norm_sub_rev (b.val : ℂ) (lowPoint b.val), norm_lowPoint_sub] at h2
    linarith

end PlatExterior

end Braid
