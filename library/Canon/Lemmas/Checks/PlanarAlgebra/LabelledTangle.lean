import Canon.Lemmas.PlanarAlgebra.ClosureCyclic
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.AllTangles

/-!
# Labelled tangles and the planar operad

A labelled tangle, an element of `PlanarAlgebraB.TangleB`, is a list of slices up to three moves.
Here such a list is drawn as a tangle of the planar operad. In a picture in standard form all marked
points of a disc are on its top edge. So the lower end points of every box are led up on the right
of the box, and those of the whole tangle on the right of all the rest.

## Main definitions

* `Checks.LabelledTangle.IsDrawing`: a picture draws a list of slices with labelled boxes.

## Main results

* `Checks.LabelledTangle.exists_isDrawing`: every list of slices has a drawing.
* `Checks.LabelledTangle.exists_isDrawing_of_picture`: every planar tangle whose discs have labels
  is the drawing of a list of slices.
* `Checks.LabelledTangle.ofWord_eq_iff`: two lists of slices give one labelled tangle exactly when
  they have drawings with the same labels which are equal in the planar operad.
-/

universe u

namespace Checks.LabelledTangle

/-! ### Isotopies of labelled tangles -/

section Reductions

open PlanarAlgebraB

variable {L : ℕ → Type u} {k : ℕ} {w w' w'' u v l l' : List (Slice L)}

/-- Wherever the list of slices `w` fits, it is isotopic to `w'`. -/
def RedB (w w' : List (Slice L)) : Prop :=
  ∀ s a b, Valid s a w b → IsotopicB s a b w w'

/-- Every list of slices reduces to itself. -/
theorem RedB.refl (w : List (Slice L)) : RedB w w :=
  fun s a b _ => IsotopicB.refl s a b w

/-- Reductions can be composed. -/
theorem RedB.trans (h : RedB w w') (h' : RedB w' w'') : RedB w w'' := fun s a b hw =>
  (h s a b hw).trans (h' s a b ((h s a b hw).valid_iff.1 hw))

/-- Two lists, one below the other, are reduced separately. -/
theorem RedB.append (h : RedB u w) (h' : RedB v w') : RedB (u ++ v) (w ++ w') := by
  intro s a b hw
  obtain ⟨c, hu, hv⟩ := hw.of_append
  have h₁ := h s a c hu
  exact (h₁.append_right hv).trans ((h' s c b hv).append_left (h₁.valid_iff.1 hu))

/-- A reduction inside a list, between lists given in any form. -/
theorem RedB.at (h : RedB l l') (u v : List (Slice L)) (hw : w = u ++ l ++ v)
    (hw' : u ++ l' ++ v = w') : RedB w w' := by
  subst hw hw'
  exact ((RedB.refl u).append h).append (.refl v)

/-- A reduction is reflected in a horizontal line. -/
theorem RedB.reflect [∀ k, InvolutiveStar (L k)] (h : RedB w w') :
    RedB (starWord w) (starWord w') := by
  intro s a b hw
  have h₁ := hw.star
  rw [starWord_involutive] at h₁
  exact (h s b a h₁).reflect

/-- A zigzag is removed. -/
theorem redB_snake (h : Snake l) : RedB l [] := fun s a b hw => by
  simpa using IsotopicB.of_snake (u := []) (v := []) h (by simpa using hw)

/-- The list `v` moves above the list `u`, which lies on its left. -/
theorem redB_up {s : Bool} {a b p q q' : ℕ} (hu : Valid s a u b) (v : List (Slice L))
    (hq : q = p + b) (hq' : q' = p + a) :
    RedB (u.map (Slice.shift p) ++ v.map (Slice.shift q))
      (v.map (Slice.shift q') ++ u.map (Slice.shift p)) := by
  intro s' a' b' hw
  simpa using IsotopicB.interchange u hu v p q q' hq hq' [] [] (by simpa using hw)

/-- The list `v` moves below the list `u`, which lies on its left. -/
theorem redB_down {s : Bool} {a b p q q' : ℕ} (hu : Valid s a u b) (v : List (Slice L))
    (hq : q = p + b) (hq' : q' = p + a) :
    RedB (v.map (Slice.shift q') ++ u.map (Slice.shift p))
      (u.map (Slice.shift p) ++ v.map (Slice.shift q)) := by
  let _ : ∀ k, InvolutiveStar (L k) := fun _ => { star := id, star_involutive := fun _ => rfl }
  have h := (redB_up hu.star (starWord v) hq' hq).reflect
  simpa only [starWord_append, starWord_map_shift, starWord_involutive] using h

/-- Parallel zigzags are removed. -/
theorem redB_zigzags (p n : ℕ) : RedB (L := L)
    ((nestCaps n).map (Slice.shift (p + n)) ++ (nestCups n).map (Slice.shift p)) [] := by
  intro s a b hw
  simpa using IsotopicB.zigzag_left n p (p + n) rfl [] [] (by simpa using hw)

/-- The lower strings of a box are straightened. -/
theorem redB_box (p : ℕ) (x : L k) : RedB ((nestCaps k).map (Slice.shift (p + k)) ++
    Slice.box p x :: (nestCups k).map (Slice.shift p)) [Slice.box p x] := by
  have hx : Valid false k [Slice.box 0 x] k :=
    ⟨⟨(Nat.zero_add k).le, rfl⟩, Nat.sub_add_cancel le_rfl⟩
  exact (RedB.at (redB_down (p := p) hx (nestCaps k) rfl rfl) []
    ((nestCups k).map (Slice.shift p)) (by simp [Slice.shift_box]) rfl).trans
    (RedB.at (redB_zigzags p k) [Slice.box p x] [] (by simp [Slice.shift_box]) rfl)

/-- A full turn of a box whose lower strings are led up on its right. -/
theorem redB_turn (p : ℕ) (x : L k) :
    RedB (Slice.box p x :: (nestCups k).map (Slice.shift p))
      ((nestCaps (k + k)).map (Slice.shift p) ++ (Slice.box (p + (k + k)) x ::
        (nestCups k).map (Slice.shift (p + (k + k)))) ++
          (nestCups (k + k)).map (Slice.shift p)) := by
  let _ : ∀ k, InvolutiveStar (L k) := fun _ => { star := id, star_involutive := fun _ => rfl }
  have h : RedB [Slice.box p x] _ := fun s a b hw => by
    simpa using IsotopicB.fullTurn x p [] [] (by simpa using hw)
  have h' := h.reflect
  have e : ∀ q, (Slice.box q x).star = Slice.box q x := fun q => rfl
  have e₀ : starWord ([] : List (Slice L)) = [] := rfl
  simp only [starWord_append, starWord_cons, starWord_map_shift, starWord_nestCups,
    starWord_nestCaps, e, e₀, List.nil_append, List.append_assoc, List.singleton_append] at h'
  refine h'.at [] ((nestCups k).map (Slice.shift p)) rfl ?_
  have h₁ := congrArg (List.map (Slice.shift p)) ((nestCups_add (L := L) k (k + k)).symm.trans
    ((congrArg nestCups (Nat.add_comm _ _)).trans (nestCups_add (k + k) k)))
  simp only [List.map_append, map_shift_map_shift] at h₁
  simp [h₁]

/-- The full turn in the other direction. -/
theorem exists_redB_turn (p : ℕ) (x : L k) :
    ∃ z, RedB (Slice.box p x :: (nestCups k).map (Slice.shift p)) z ∧
      RedB ((nestCaps (k + k)).map (Slice.shift (p + (k + k))) ++ (Slice.box (p + (k + k)) x ::
        (nestCups k).map (Slice.shift (p + (k + k)))) ++
          (nestCups (k + k)).map (Slice.shift p)) z := by
  refine ⟨_, fun s a b hw => ?_, RedB.at (redB_box (p + (k + k)) x)
    ((nestCaps k).map (Slice.shift (p + (k + k)))) ((nestCups (k + k)).map (Slice.shift p)) ?_ rfl⟩
  · have h := IsotopicB.box_nestCups x p (p + k) rfl [] [] (by simpa using hw)
    simpa only [List.nil_append, List.append_nil, halfTurn, List.map_append, List.map_cons,
      map_shift_map_shift, nestCups_add, List.append_assoc, List.cons_append, Slice.shift_box,
      Nat.add_assoc] using h
  · simp only [nestCaps_add, List.map_append, map_shift_map_shift, List.append_assoc,
      List.cons_append]

end Reductions

open ShadedPlanar FurtherNotions.PlanarIsotopy

variable {ι : Type} {L : ℕ → Type u} {X : ι → Colour} {f : ι → Sigma L} {s : Bool} {a b m : ℕ}

/-! ### Names and labels

In a list of slices that is read downwards the boxes may have names first, which are then replaced
by labels. -/

section Labels

variable {x y : List (Slice ι)}

/-- The colours of the discs that stand for boxes with the labels `f i`. -/
abbrev colour (f : ι → Sigma L) : ι → Colour :=
  fun i => (false, (f i).1)

/-- A slice read downwards, in which the box `i` gets the label `f i`. -/
def labelSlice (f : ι → Sigma L) : Slice ι → PlanarAlgebraB.Slice L
  | .min p => .cup p
  | .max p => .cap p
  | .disc p i => .box p (f i).2

/-- A list of slices read downwards, in which the box `i` gets the label `f i`. -/
def label (f : ι → Sigma L) (x : List (Slice ι)) : List (PlanarAlgebraB.Slice L) :=
  x.map (labelSlice f)

/-- Labels are given to two lists, one below the other, separately. -/
theorem label_append (x y : List (Slice ι)) : label f (x ++ y) = label f x ++ label f y :=
  List.map_append

/-- Labels are given to the first slice and to the others separately. -/
theorem label_cons (g : Slice ι) (x : List (Slice ι)) :
    label f (g :: x) = labelSlice f g :: label f x :=
  rfl

/-- Labels do not depend on the strands on the left. -/
theorem label_sh (p : ℕ) (x : List (Slice ι)) :
    label f (sh p x) = (label f x).map (PlanarAlgebraB.Slice.shift p) := by
  simp only [label, sh, List.map_map]
  refine List.map_congr_left fun g _ => ?_
  cases g <;> rfl

/-- Nested minima, read downwards, are nested cups. -/
theorem label_mins (p n : ℕ) : label f (mins p n).reverse =
    (PlanarAlgebraB.nestCups n).map (PlanarAlgebraB.Slice.shift p) := by
  simp only [label, mins, PlanarAlgebraB.nestCups, ← List.map_reverse, List.map_map]
  rfl

/-- Nested maxima, read downwards, are nested caps. -/
theorem label_maxes (p n : ℕ) : label f (maxes p n).reverse =
    (PlanarAlgebraB.nestCaps n).map (PlanarAlgebraB.Slice.shift p) := by
  simp only [label, maxes, PlanarAlgebraB.nestCaps, ← List.map_reverse, List.map_map,
    List.reverse_reverse]
  rfl

/-- A slice at another position has the same label there. -/
theorem labelSlice_setPos (g : Slice ι) (q : ℕ) :
    labelSlice f (g.setPos q) = (q, (labelSlice f g).2) := by
  cases g <;> rfl

/-- A slice with a label stands where it stood before. -/
theorem pos_labelSlice (g : Slice ι) : (labelSlice f g).pos = g.pos := by
  cases g <;> rfl

/-- The slice of a box whose label is known. -/
theorem labelSlice_disc {i : ι} {k p : ℕ} {c : L k} (h : f i = ⟨k, c⟩) :
    labelSlice f (.disc p i) = PlanarAlgebraB.Slice.box p c :=
  congrArg (fun y => (p, Sum.inr y)) h

/-- Only boxes get labels. -/
theorem exists_eq_disc {g : Slice ι} {k p : ℕ} {c : L k}
    (h : labelSlice f g = PlanarAlgebraB.Slice.box p c) : ∃ i, f i = ⟨k, c⟩ ∧ g = .disc p i := by
  cases g with
  | min q => cases h
  | max q => cases h
  | disc q i =>
    obtain rfl : q = p := congrArg Prod.fst h
    exact ⟨i, Sum.inr.inj (congrArg Prod.snd h), rfl⟩

/-- Read in the other direction, a list has its discs in the opposite order. -/
theorem discs_reverse (x : List (Slice ι)) : discs x.reverse = (discs x).reverse :=
  List.filterMap_reverse

/-- A list of cups and caps is determined by its labelled list. -/
theorem eq_of_label_eq (h : label f x = label f y) (hy : discs y = []) : x = y := by
  induction y generalizing x with
  | nil => exact List.map_eq_nil_iff.1 h
  | cons k y ih =>
    obtain ⟨g, x, rfl, hg, hx⟩ := List.map_eq_cons_iff.1 h
    rw [discs_cons, List.append_eq_nil_iff] at hy
    rw [ih hx hy.2]
    cases k with
    | disc p i => simp [Slice.name?] at hy
    | min p => cases g <;> cases hg; rfl
    | max p => cases g <;> cases hg; rfl

/-- The boxes of a list of slices can be numbered. -/
theorem exists_label_eq (w : List (PlanarAlgebraB.Slice L)) :
    ∃ (n : ℕ) (f : Fin n → Sigma L) (x : List (Slice (Fin n))),
      label f x = w ∧ (discs x).Nodup ∧ ∀ i, i ∈ discs x := by
  induction w with
  | nil => exact ⟨0, Fin.elim0, [], rfl, List.nodup_nil, fun i => i.elim0⟩
  | cons g w ih =>
    obtain ⟨n, f, x, rfl, h₁, h₂⟩ := ih
    obtain ⟨p, (_ | _) | c⟩ := g
    · exact ⟨n, f, .min p :: x, rfl, h₁, h₂⟩
    · exact ⟨n, f, .max p :: x, rfl, h₁, h₂⟩
    · have hd : discs (.disc p 0 :: x.map fun g => (g.map Fin.succ).shift 0) =
          0 :: (discs x).map Fin.succ := by
        rw [discs_cons, discs_map_shift]
        rfl
      refine ⟨n + 1, Fin.cons c f, .disc p 0 :: x.map fun g => (g.map Fin.succ).shift 0,
        congrArg (_ :: ·) (List.map_map.trans (List.map_congr_left fun g _ => ?_)), ?_, ?_⟩
      · cases g <;> simp [labelSlice, Slice.map, Slice.shift, Slice.setPos, Slice.pos]
        rfl
      · rw [hd]
        exact List.nodup_cons.2 ⟨by simp, h₁.map (Fin.succ_injective n)⟩
      · rw [hd]
        exact Fin.cases List.mem_cons_self fun i =>
          List.mem_cons_of_mem _ (List.mem_map_of_mem (h₂ i))

/-- The shadings of labelled tangles and of pictures are the same. -/
theorem shade_eq (s : Bool) (p : ℕ) : PlanarAlgebraB.shade s p = shade s p := by
  induction p with
  | zero => simp [PlanarAlgebraB.shade, shade]
  | succ p ih => simp [PlanarAlgebraB.shade, ih, shade]

end Labels

/-! ### Drawings of labelled tangles -/

section Drawing

variable {x y : List (Slice ι)}

/-- A slice of a labelled tangle in a picture: the lower end points of a box are led up on its
right. -/
def upSlice (X : ι → Colour) : Slice ι → List (Slice ι)
  | .min p => [.min p]
  | .max p => [.max p]
  | .disc p i => .disc p i :: maxes (p + (X i).2) (X i).2

/-- The slices of a labelled tangle in a picture, which is read upwards. -/
def up (X : ι → Colour) (x : List (Slice ι)) : List (Slice ι) :=
  x.reverse.flatMap (upSlice X)

/-- The picture of a labelled tangle with `b` end points on its lower edge, which are led up on the
right of the tangle. -/
def draw (X : ι → Colour) (b : ℕ) (x : List (Slice ι)) : List (Slice ι) :=
  mins 0 b ++ up X x

/-- The picture `T` is a drawing of the list of slices `w`, which has `b` end points on its lower
edge: its discs are the boxes of `w`, the disc `i` being a box with the label `f i`. -/
def IsDrawing {Y : Colour} (f : ι → Sigma L) (b : ℕ) (w : List (PlanarAlgebraB.Slice L))
    (T : Picture (colour f) Y) : Prop :=
  ∃ x, label f x = w ∧ T.word = draw (colour f) b x

/-- Of two lists of slices, the lower one is drawn first. -/
theorem up_append (x y : List (Slice ι)) : up X (x ++ y) = up X y ++ up X x := by
  simp [up]

/-- The top slice is drawn last. -/
theorem up_cons (g : Slice ι) (x : List (Slice ι)) : up X (g :: x) = up X x ++ upSlice X g := by
  simp [up]

/-- Nested minima are drawn as they are. -/
theorem up_mins (p n : ℕ) : up X (mins p n).reverse = mins p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mins_succ, List.reverse_append, up_append, ih]; rfl

/-- Nested maxima are drawn as they are. -/
theorem up_maxes (p n : ℕ) : up X (maxes p n).reverse = maxes p n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [maxes_succ, List.reverse_cons, up_append, ih]; rfl

/-- A picture has the boxes of the labelled tangle as its discs, in the opposite order. -/
theorem discs_up (x : List (Slice ι)) : discs (up X x) = (discs x).reverse := by
  induction x with
  | nil => rfl
  | cons g x ih =>
    rw [up_cons, discs_append, ih, discs_cons, List.reverse_append]
    refine congrArg _ ?_
    cases g with
    | min p => rfl
    | max p => rfl
    | disc p i => exact (discs_cons _ _).trans (congrArg _ (discs_maxes _ _))

/-- A slice is drawn alike at every position. -/
theorem upSlice_setPos (g : Slice ι) (p q : ℕ) :
    upSlice X (g.setPos (p + q)) = sh p (upSlice X (g.setPos q)) := by
  cases g <;> simp [upSlice, Slice.setPos, sh_maxes, Nat.add_assoc]

/-- In a picture a slice joins as many strands as before. -/
theorem runs_upSlice (g : Slice ι) : Runs (colour f) (labelSlice f g).bot
    (upSlice (colour f) (g.setPos 0)) (labelSlice f g).top := by
  cases g with
  | min p => exact ⟨le_rfl, rfl⟩
  | max p => exact ⟨le_rfl, rfl⟩
  | disc p i =>
    refine ⟨Nat.zero_le _, ?_⟩
    have h := runs_maxes (X := colour f) (le_refl (f i).1) (f i).1
    show Runs (colour f) ((f i).1 - 0 + 2 * (f i).1) (maxes (0 + (f i).1) (f i).1) (f i).1
    rwa [Nat.zero_add]

/-- The slices of a valid labelled tangle fit in the picture, with `r` strands on their right. -/
theorem valid_up (h : PlanarAlgebraB.Valid s a (label f x) b) (r : ℕ) :
    Valid (colour f) s (b + r) (up (colour f) x) (a + r) := by
  induction x generalizing a with
  | nil => exact congrArg (· + r) (Eq.symm h)
  | cons g x ih =>
    rw [up_cons]
    refine (ih h.2).append (valid_iff.2 ⟨?_, ?_⟩)
    · have h₁ := (runs_upSlice (f := f) g).shift g.pos (a - (labelSlice f g).top - g.pos + r)
      rw [← upSlice_setPos, Nat.add_zero, setPos_pos] at h₁
      have h₂ := h.1.pos_add_top_le
      rw [pos_labelSlice] at h₂
      rwa [show g.pos + (labelSlice f g).bot + (a - (labelSlice f g).top - g.pos + r) =
        a - (labelSlice f g).top + (labelSlice f g).bot + r by omega,
        show g.pos + (labelSlice f g).top + (a - (labelSlice f g).top - g.pos + r) = a + r by
          omega] at h₁
    · cases g with
      | min p => exact isShaded_cons.2 ⟨nofun, isShaded_nil _ _⟩
      | max p => exact isShaded_cons.2 ⟨nofun, isShaded_nil _ _⟩
      | disc p i =>
        exact isShaded_cons.2 ⟨fun _ _ => (shade_eq s p).symm.trans h.1.2, isShaded_maxes _ _ _ _⟩

/-- The picture of a valid labelled tangle is valid. -/
theorem valid_draw (h : PlanarAlgebraB.Valid s a (label f x) b) :
    Valid (colour f) s 0 (draw (colour f) b x) (a + b) := by
  have h₁ := runs_mins (X := colour f) (le_refl 0) b
  rw [Nat.zero_add, two_mul] at h₁
  exact (valid_iff.2 ⟨h₁, isShaded_mins _ _ _ _⟩).append (valid_up h b)

/-- Every list of slices has a drawing. -/
theorem exists_isDrawing {w : List (PlanarAlgebraB.Slice L)} (hm : 2 * m = a + b)
    (hw : PlanarAlgebraB.Valid s a w b) :
    ∃ (n : ℕ) (f : Fin n → Sigma L) (T : Picture (colour f) (s, m)), IsDrawing f b w T := by
  obtain ⟨n, f, x, rfl, h₁, h₂⟩ := exists_label_eq w
  have hd : discs (draw (colour f) b x) = (discs x).reverse := by
    rw [draw, discs_append, discs_mins, discs_up, List.nil_append]
  exact ⟨n, f, ⟨draw (colour f) b x, hm ▸ valid_draw hw, hd ▸ List.nodup_reverse.2 h₁,
    fun i => hd ▸ List.mem_reverse.2 (h₂ i)⟩, x, rfl, rfl⟩

end Drawing

/-! ### Moves of labelled tangles are isotopies of drawings -/

section Moves

variable {x y : List (Slice ι)}

/-- Some of the strands of a disc are straightened. -/
theorem red_disc (X : ι → Colour) (p : ℕ) (i : ι) :
    Red X (mins p (X i).2 ++ .disc p i :: maxes (p + (X i).2) (X i).2) [.disc p i] := by
  have hd : Runs X 0 [.disc 0 i] (2 * (X i).2) := ⟨le_rfl, Nat.zero_add _⟩
  refine (Red.at (Red.up_list hd (p := p) (q := p) (q' := p + 2 * (X i).2) le_rfl rfl
    (mins 0 (X i).2)) [] (maxes (p + (X i).2) (X i).2) (by simp [sh_mins]) rfl).trans
    (Red.at (Red.zigzags X (p + (X i).2) (X i).2) [.disc p i] [] ?_ rfl)
  simp [sh_mins, two_mul, Nat.add_assoc]

/-- A full turn of a disc, in either direction. -/
theorem red_turn {p q : ℕ} {i : ι} (hq : q = p + 2 * (X i).2 ∨ q = p) :
    Red X [.disc p i] (mins p (2 * (X i).2) ++
      .disc (p + 2 * (X i).2) i :: maxes q (2 * (X i).2)) := by
  refine Red.of_step ⟨[], [], _, _, rfl, (List.append_nil _).symm, Or.inr (Or.inr ⟨p, i, rfl,
    by rcases hq with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]⟩)⟩ fun a b h => ?_
  have hp : p ≤ a := h.1
  obtain rfl : a + 2 * (X i).2 = b := h.2
  refine (runs_mins hp (2 * (X i).2)).append ⟨?_, ?_⟩
  · show p + 2 * (X i).2 + 0 ≤ _
    omega
  · have h₁ := runs_maxes (X := X) (show q ≤ a + 2 * (X i).2 by omega) (2 * (X i).2)
    rwa [show a + 2 * (X i).2 + 2 * (2 * (X i).2) =
      a + 2 * (2 * (X i).2) - 0 + 2 * (X i).2 by omega] at h₁

/-- A full turn of a box in a picture. -/
theorem red_upSlice (p : ℕ) (i : ι) : Red X (upSlice X (.disc p i)) (mins p (2 * (X i).2) ++
    upSlice X (.disc (p + 2 * (X i).2) i) ++ maxes (p + (X i).2) (2 * (X i).2)) := by
  refine Red.at (red_turn (p := p) (i := i) (Or.inl rfl)) [] (maxes (p + (X i).2) (X i).2) rfl ?_
  have h := (maxes_add (ι := ι) (p + (X i).2) (X i).2 (2 * (X i).2)).symm.trans
    ((congrArg _ (Nat.add_comm _ _)).trans (maxes_add (p + (X i).2) (2 * (X i).2) (X i).2))
  rw [show p + (X i).2 + (X i).2 = p + 2 * (X i).2 by omega,
    show p + (X i).2 + 2 * (X i).2 = p + 2 * (X i).2 + (X i).2 by omega] at h
  simp [upSlice, h]

/-- The full turn in the other direction. -/
theorem exists_red_upSlice (p : ℕ) (i : ι) : ∃ z, Red X (upSlice X (.disc p i)) z ∧
    Red X (mins (p + (X i).2) (2 * (X i).2) ++ upSlice X (.disc (p + 2 * (X i).2) i) ++
      maxes p (2 * (X i).2)) z := by
  have h : Runs X (X i).2 (mins (X i).2 (X i).2 ++ .disc (2 * (X i).2) i :: maxes 0 (2 * (X i).2))
      (X i).2 := by
    refine (runs_mins le_rfl (X i).2).append ⟨?_, ?_⟩
    · show 2 * (X i).2 + 0 ≤ _
      omega
    · have h₁ := runs_maxes (X := X) (Nat.zero_le (X i).2) (2 * (X i).2)
      rwa [show (X i).2 + 2 * (2 * (X i).2) = (X i).2 + 2 * (X i).2 - 0 + 2 * (X i).2 by
        omega] at h₁
  refine ⟨sh p (mins (X i).2 (X i).2 ++ .disc (2 * (X i).2) i :: maxes 0 (2 * (X i).2)),
    (Red.at (red_turn (p := p) (i := i) (Or.inr rfl)) [] (maxes (p + (X i).2) (X i).2) rfl ?_).trans
      ((Red.at (Red.down_list h (p := p) (q := p + (X i).2) (q' := p + (X i).2) le_rfl rfl
        (maxes 0 (X i).2)) (mins p (X i).2) [] rfl rfl).trans
        (Red.at (Red.zigzags' X p (X i).2) [] (sh p _) ?_ rfl)),
    Red.at (red_disc X (p + 2 * (X i).2) i) (mins (p + (X i).2) (X i).2)
      (maxes p (2 * (X i).2)) ?_ ?_⟩
  · simp [sh_mins, sh_maxes, two_mul, mins_add]
  · simp [sh_mins, sh_maxes]
  · simp [upSlice, two_mul, mins_add, Nat.add_assoc]
  · simp [sh_mins, sh_maxes]

/-- The pictures of `x` and `y` reduce to one picture. -/
def Joined (f : ι → Sigma L) (x y : List (Slice ι)) : Prop :=
  ∃ z, Red (colour f) (up (colour f) x) z ∧ Red (colour f) (up (colour f) y) z

/-- Two lists whose pictures reduce to one picture may stand inside a longer list. -/
theorem Joined.mid (h : Joined f x y) (u v : List (Slice ι)) :
    Joined f (u ++ x ++ v) (u ++ y ++ v) := by
  obtain ⟨z, h₁, h₂⟩ := h
  refine ⟨up (colour f) v ++ z ++ up (colour f) u, h₁.at _ _ ?_ rfl, h₂.at _ _ ?_ rfl⟩ <;>
  simp [up_append]

/-- An exchange of heights can be seen in the pictures. -/
theorem joined_exchange (g h : Slice ι) (d : ℕ) :
    Joined f [g, h.setPos (g.pos + (labelSlice f g).bot + d)]
      [h.setPos (g.pos + (labelSlice f g).top + d), g] := by
  refine ⟨_, Red.at (Red.up_list (runs_upSlice (f := f) g) (p := g.pos)
    (q' := g.pos + (labelSlice f g).top) le_rfl (by omega) (upSlice (colour f) (h.setPos d))) [] []
    ?_ rfl, Red.at (Red.refl _ _) [] [] ?_ rfl⟩ <;>
  simp [up, ← upSlice_setPos, setPos_pos]

/-- A move of labelled tangles carries the names of the boxes along, in both directions. -/
theorem exists_joined {w w' : List (PlanarAlgebraB.Slice L)}
    (h : PlanarAlgebraB.Step (fun _ => True) w w') :
    (∀ x, label f x = w → ∃ y, label f y = w' ∧ Joined f x y) ∧
      ∀ y, label f y = w' → ∃ x, label f x = w ∧ Joined f x y := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  suffices h : (∀ x, label f x = l → ∃ y, label f y = l' ∧ Joined f x y) ∧
      ∀ y, label f y = l' → ∃ x, label f x = l ∧ Joined f x y by
    constructor
    · intro x hx
      obtain ⟨x₁₂, x₃, rfl, h₁, rfl⟩ := List.map_eq_append_iff.1 hx
      obtain ⟨x₁, x₂, rfl, rfl, h₂⟩ := List.map_eq_append_iff.1 h₁
      obtain ⟨y, rfl, hy⟩ := h.1 x₂ h₂
      exact ⟨x₁ ++ y ++ x₃, by simp only [label_append]; rfl, hy.mid x₁ x₃⟩
    · intro y hy
      obtain ⟨y₁₂, y₃, rfl, h₁, rfl⟩ := List.map_eq_append_iff.1 hy
      obtain ⟨y₁, y₂, rfl, rfl, h₂⟩ := List.map_eq_append_iff.1 h₁
      obtain ⟨x, rfl, hx⟩ := h.2 y₂ h₂
      exact ⟨y₁ ++ x ++ y₃, by simp only [label_append]; rfl, hx.mid y₁ y₃⟩
  obtain ⟨⟨p, hl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨p, k, c, -, rfl, h⟩ := h
  · obtain ⟨x₀, rfl, h₀, hj⟩ : ∃ x₀, l = label f x₀ ∧ discs x₀ = [] ∧ Joined f x₀ [] := by
      obtain rfl | rfl := hl
      · exact ⟨[.max p, .min (p + 1)], rfl, rfl, [], Red.zigzag' _ p, Red.refl _ _⟩
      · exact ⟨[.max (p + 1), .min p], rfl, rfl, [], Red.zigzag _ p, Red.refl _ _⟩
    exact ⟨fun x hx => ⟨[], rfl, eq_of_label_eq hx h₀ ▸ hj⟩,
      fun y hy => ⟨x₀, rfl, List.map_eq_nil_iff.1 hy ▸ hj⟩⟩
  · have key : ∀ (h : Slice ι) (q : ℕ), labelSlice f h = (q, t) → h.setPos q = h ∧
        ∀ q', labelSlice f (h.setPos q') = (q', t) := fun h q hh => by
      obtain rfl : h.pos = q := (pos_labelSlice h).symm.trans (congrArg Prod.fst hh)
      exact ⟨setPos_pos h, fun q' => (labelSlice_setPos h q').trans (congrArg (q', ·.2) hh)⟩
    constructor
    · intro x hx
      obtain ⟨g, x, rfl, rfl, h₁⟩ := List.map_eq_cons_iff.1 hx
      obtain ⟨h, x, rfl, hh, h₂⟩ := List.map_eq_cons_iff.1 h₁
      obtain rfl := List.map_eq_nil_iff.1 h₂
      rw [pos_labelSlice] at hh ⊢
      have hj := joined_exchange (f := f) g h d
      rw [(key h _ hh).1] at hj
      exact ⟨[h.setPos _, g], congrArg ([·, labelSlice f g]) ((key h _ hh).2 _), hj⟩
    · intro y hy
      obtain ⟨h, y, rfl, hh, h₁⟩ := List.map_eq_cons_iff.1 hy
      obtain ⟨g, y, rfl, rfl, h₂⟩ := List.map_eq_cons_iff.1 h₁
      obtain rfl := List.map_eq_nil_iff.1 h₂
      rw [pos_labelSlice] at hh ⊢
      have hj := joined_exchange (f := f) g h d
      rw [(key h _ hh).1] at hj
      exact ⟨[g, h.setPos _], congrArg ([labelSlice f g, ·]) ((key h _ hh).2 _), hj⟩
  · obtain ⟨q, q', hq, rfl⟩ : ∃ q q', (q = p ∧ q' = p + k ∨ q = p + k ∧ q' = p) ∧
        l' = label f (maxes q (k + k)).reverse ++ PlanarAlgebraB.Slice.box (p + (k + k)) c ::
          label f (mins q' (k + k)).reverse := by
      obtain rfl | rfl := h
      · refine ⟨p, p + k, Or.inl ⟨rfl, rfl⟩, ?_⟩
        simp [label, mins, maxes, Function.comp_def, labelSlice]
      · refine ⟨p + k, p, Or.inr ⟨rfl, rfl⟩, ?_⟩
        simp [label, mins, maxes, Function.comp_def, labelSlice]
    have key : ∀ i, f i = ⟨k, c⟩ → Joined f [.disc p i] ((maxes q (k + k)).reverse ++
        .disc (p + (k + k)) i :: (mins q' (k + k)).reverse) := by
      intro i hi
      obtain rfl : (f i).1 = k := congrArg Sigma.fst hi
      rw [Joined, up_append, up_cons, up_cons, up_mins, up_maxes, ← two_mul]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hq
      · exact exists_red_upSlice (X := colour f) q i
      · exact ⟨_, red_upSlice (X := colour f) q' i, Red.refl _ _⟩
    constructor
    · intro x hx
      obtain ⟨g, x, rfl, hg, hx⟩ := List.map_eq_cons_iff.1 hx
      obtain rfl := List.map_eq_nil_iff.1 hx
      obtain ⟨i, hi, rfl⟩ := exists_eq_disc hg
      refine ⟨_, ?_, key i hi⟩
      rw [label_append, label_cons, labelSlice_disc hi]
    · intro y hy
      obtain ⟨y₁, y₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hy
      obtain ⟨g, y₃, rfl, hg, h₃⟩ := List.map_eq_cons_iff.1 h₂
      obtain ⟨i, hi, rfl⟩ := exists_eq_disc hg
      refine ⟨[.disc p i], congrArg ([·]) (labelSlice_disc hi), ?_⟩
      rw [eq_of_label_eq h₁ (by simp [discs_reverse]), eq_of_label_eq h₃ (by simp [discs_reverse])]
      exact key i hi

/-- Lists of slices that give one labelled tangle are isotopic when they are read upwards, with any
names of the boxes of one of them. -/
theorem exists_isoIn_up {w w' : List (PlanarAlgebraB.Slice L)} {hw : PlanarAlgebraB.Valid s a w b}
    {hw' : PlanarAlgebraB.Valid s a w' b}
    (h : PlanarAlgebraB.TangleB.ofWord w hw = PlanarAlgebraB.TangleB.ofWord w' hw')
    {x : List (Slice ι)} (hx : label f x = w) :
    ∃ y, label f y = w' ∧ IsoIn (colour f) b a (up (colour f) x) (up (colour f) y) := by
  have key : ∀ x y, PlanarAlgebraB.Valid s a (label f x) b →
      PlanarAlgebraB.Valid s a (label f y) b → Joined f x y →
      IsoIn (colour f) b a (up (colour f) x) (up (colour f) y) := by
    rintro x y hx hy ⟨z, h₁, h₂⟩
    exact (h₁ _ _ (valid_iff.1 (valid_up hx 0)).1).2.trans
      (h₂ _ _ (valid_iff.1 (valid_up hy 0)).1).2.symm
  suffices H : ∀ {w w' : {w : List (PlanarAlgebraB.Slice L) // PlanarAlgebraB.Valid s a w b}},
      Relation.EqvGen (fun w w' => PlanarAlgebraB.Step (fun _ => True) w.1 w'.1) w w' →
      (∀ x, label f x = w.1 → ∃ y, label f y = w'.1 ∧
        IsoIn (colour f) b a (up (colour f) x) (up (colour f) y)) ∧
      ∀ y, label f y = w'.1 → ∃ x, label f x = w.1 ∧
        IsoIn (colour f) b a (up (colour f) y) (up (colour f) x) from
    (H (Quot.eqvGen_exact h)).1 x hx
  intro w w' h
  induction h with
  | rel w w' h =>
    obtain ⟨h₁, h₂⟩ := exists_joined (f := f) h
    constructor
    · intro x hx
      obtain ⟨y, hy, hj⟩ := h₁ x hx
      exact ⟨y, hy, key x y (hx ▸ w.2) (hy ▸ w'.2) hj⟩
    · intro y hy
      obtain ⟨x, hx, hj⟩ := h₂ y hy
      exact ⟨x, hx, (key x y (hx ▸ w.2) (hy ▸ w'.2) hj).symm⟩
  | refl w => exact ⟨fun x hx => ⟨x, hx, IsoIn.refl ..⟩, fun x hx => ⟨x, hx, IsoIn.refl ..⟩⟩
  | symm w w' _ ih => exact ih.symm
  | trans w w' w'' _ _ ih₁ ih₂ =>
    constructor
    · intro x hx
      obtain ⟨y, hy, h₁⟩ := ih₁.1 x hx
      obtain ⟨z, hz, h₂⟩ := ih₂.1 y hy
      exact ⟨z, hz, h₁.trans h₂⟩
    · intro z hz
      obtain ⟨y, hy, h₁⟩ := ih₂.2 z hz
      obtain ⟨x, hx, h₂⟩ := ih₁.2 y hy
      exact ⟨x, hx, h₁.trans h₂⟩

/-- Lists that are isotopic when they are read upwards have isotopic pictures. -/
theorem isoIn_draw {x y : List (Slice ι)} (h : IsoIn X b a (up X x) (up X y)) :
    IsoIn X 0 (a + b) (draw X b x) (draw X b y) := by
  have h₁ := h.shift 0 b
  have h₂ := runs_mins (X := X) (le_refl 0) b
  rw [Nat.zero_add, two_mul] at h₂
  rw [sh_zero, sh_zero, Nat.zero_add, Nat.zero_add] at h₁
  exact h₁.append_left h₂

end Moves

/-! ### Isotopies of pictures are isotopies of labelled tangles

A picture is read downwards again. Of the strands of a disc, which all start at its top edge, the
last ones are led down on its right, and so are the last strands of the whole picture. -/

section Down

variable {w w' : List (Slice ι)}

/-- A slice of a picture, read downwards: the disc is a box, and cups on its lower side join the
last strands of the disc to the lower end points of the box. -/
def downSlice (X : ι → Colour) : Slice ι → List (Slice ι)
  | .min p => [.min p]
  | .max p => [.max p]
  | .disc p i => .disc p i :: (mins p (X i).2).reverse

/-- A picture read downwards. -/
def down (X : ι → Colour) (w : List (Slice ι)) : List (Slice ι) :=
  w.reverse.flatMap (downSlice X)

/-- The labelled tangle of a picture: the last `b` strands are led down on its right. -/
def undraw (f : ι → Sigma L) (a b : ℕ) (w : List (Slice ι)) : List (PlanarAlgebraB.Slice L) :=
  (PlanarAlgebraB.nestCaps b).map (PlanarAlgebraB.Slice.shift a) ++ label f (down (colour f) w)

/-- Of two parts of a picture, the upper one is read first. -/
theorem down_append (w w' : List (Slice ι)) : down X (w ++ w') = down X w' ++ down X w := by
  simp [down]

/-- The lowest slice of a picture is read last. -/
theorem down_cons (g : Slice ι) (w : List (Slice ι)) :
    down X (g :: w) = down X w ++ downSlice X g := by
  simp [down]

/-- The only slice of a picture is read. -/
theorem down_singleton (g : Slice ι) : down X [g] = downSlice X g := by
  simp [down]

/-- Nested minima are read in the opposite order. -/
theorem down_mins (p n : ℕ) : down X (mins p n) = (mins p n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mins_succ, down_append, ih, List.reverse_append]; rfl

/-- Nested maxima are read in the opposite order. -/
theorem down_maxes (p n : ℕ) : down X (maxes p n) = (maxes p n).reverse := by
  induction n with
  | zero => rfl
  | succ n ih => rw [maxes_succ, down_cons, ih, List.reverse_cons]; rfl

/-- A slice is read alike at every position. -/
theorem downSlice_setPos (g : Slice ι) (p q : ℕ) :
    downSlice X (g.setPos (p + q)) = sh p (downSlice X (g.setPos q)) := by
  cases g <;> simp [downSlice, Slice.setPos, ← sh_mins, sh]

/-- A slice of a picture is valid when it is read downwards. -/
theorem valid_downSlice {g : Slice ι} (hs : ∀ i, g.name? = some i → s = false) :
    PlanarAlgebraB.Valid s (g.out (colour f)) (label f (downSlice (colour f) (g.setPos 0)))
      g.inp := by
  cases g with
  | min p => exact ⟨le_rfl, rfl⟩
  | max p => exact ⟨le_rfl, rfl⟩
  | disc p i =>
    refine ⟨⟨?_, hs i rfl⟩, ?_⟩
    · show 0 + (f i).1 ≤ 2 * (f i).1
      omega
    · show PlanarAlgebraB.Valid s (2 * (f i).1 - (f i).1 + (f i).1)
        (label f (mins 0 (f i).1).reverse) 0
      rw [label_mins, PlanarAlgebraB.map_shift_zero]
      exact (PlanarAlgebraB.valid_nestCups s 0 (f i).1).cast (by omega) rfl

/-- A valid picture is valid when it is read downwards, with `r` strands on its right. -/
theorem valid_down (h : Valid (colour f) s a w b) (r : ℕ) :
    PlanarAlgebraB.Valid s (b + r) (label f (down (colour f) w)) (a + r) := by
  induction w generalizing a with
  | nil => exact congrArg (· + r) (Eq.symm h)
  | cons g w ih =>
    rw [down_cons, label_append]
    refine (ih h.2).append ?_
    obtain ⟨h₁, h₂⟩ := (valid_iff (w := [g]) (b := a - g.inp + g.out (colour f))).1 ⟨h.1, rfl⟩
    have h₃ := (valid_downSlice (f := f) (s := PlanarAlgebraB.shade s g.pos) fun i hi => by
      rw [shade_eq]; exact h₂ g List.mem_cons_self i hi).shift (a - g.inp - g.pos + r)
    rw [← label_sh, ← downSlice_setPos, Nat.add_zero, setPos_pos] at h₃
    have h₄ : g.pos + g.inp ≤ a := h₁.1
    exact h₃.cast (by omega) (by omega)

/-- The labelled tangle of a valid picture is valid. -/
theorem valid_undraw (h : Valid (colour f) s 0 w (a + b)) :
    PlanarAlgebraB.Valid s a (undraw f a b w) b := by
  have h₁ := (PlanarAlgebraB.valid_nestCaps (L := L) (PlanarAlgebraB.shade s a) 0 b).shift 0
  exact (h₁.cast (by omega) (by omega)).append ((valid_down h b).cast rfl (Nat.zero_add b))

/-- A move of pictures is an isotopy of labelled tangles. -/
theorem exists_redB (h : Step (colour f) w w') :
    ∃ z, RedB (label f (down (colour f) w)) z ∧ RedB (label f (down (colour f) w')) z := by
  obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
  suffices h : ∃ z, RedB (label f (down (colour f) l)) z ∧ RedB (label f (down (colour f) l')) z by
    obtain ⟨z, h₁, h₂⟩ := h
    refine ⟨_, RedB.at h₁ (label f (down (colour f) v)) (label f (down (colour f) u)) ?_ rfl,
      RedB.at h₂ (label f (down (colour f) v)) (label f (down (colour f) u)) ?_ rfl⟩ <;>
    simp [down_append, label_append]
  obtain ⟨⟨p, rfl | rfl⟩, rfl⟩ | ⟨g, h, d, rfl, rfl⟩ | ⟨p, i, rfl, h⟩ := h
  · exact ⟨[], redB_snake ⟨p, Or.inr rfl⟩, RedB.refl _⟩
  · exact ⟨[], redB_snake ⟨p, Or.inl rfl⟩, RedB.refl _⟩
  · refine ⟨_, RedB.refl _, ?_⟩
    have h₁ := redB_up (p := g.pos) (valid_downSlice (f := f) (s := false) (g := g) fun _ _ => rfl)
      (label f (downSlice (colour f) (h.setPos d))) rfl rfl
    simpa only [← label_sh, ← downSlice_setPos, Nat.add_zero, setPos_pos, ← label_append, down,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.flatMap_append,
      List.flatMap_singleton] using h₁
  · have e : ∀ q, label f (down (colour f) (mins p (2 * (f i).1) ++
        .disc (p + 2 * (f i).1) i :: maxes q (2 * (f i).1))) = _ := fun q => by
      rw [down_append, down_cons, down_mins, down_maxes, label_append, label_append, label_mins,
        label_maxes, two_mul]
    have e' : ∀ q, label f (downSlice (colour f) (.disc q i)) = _ := fun q =>
      congrArg (_ :: ·) (label_mins q (f i).1)
    rw [down_singleton, e']
    rcases h with rfl | rfl <;> rw [e, e']
    · rw [two_mul]
      exact exists_redB_turn p (f i).2
    · exact ⟨_, redB_turn p (f i).2, RedB.refl _⟩

/-- Isotopic pictures have isotopic labelled tangles. -/
theorem isotopicB_undraw (hm : 2 * m = a + b) {T T' : Picture (colour f) (s, m)}
    (h : Isotopic T T') :
    PlanarAlgebraB.IsotopicB s a b (undraw f a b T.word) (undraw f a b T'.word) := by
  have hv : ∀ T : Picture (colour f) (s, m), PlanarAlgebraB.Valid s a (undraw f a b T.word) b :=
    fun T => valid_undraw (hm ▸ T.valid)
  induction h with
  | rel T T' h =>
    obtain ⟨z, h₁, h₂⟩ := exists_redB h
    exact (((RedB.refl _).append h₁) s a b (hv T)).trans
      (((RedB.refl _).append h₂) s a b (hv T')).symm
  | refl _ => exact PlanarAlgebraB.IsotopicB.refl _ _ _ _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Down

/-! ### Drawing and reading -/

section Main

/-- A labelled tangle that is drawn and read again reduces to itself. -/
theorem redB_down_up (x : List (Slice ι)) :
    RedB (label f (down (colour f) (up (colour f) x))) (label f x) := by
  induction x with
  | nil => exact RedB.refl _
  | cons g x ih =>
    rw [up_cons, down_append, label_append]
    refine RedB.append (w := [labelSlice f g]) ?_ ih
    cases g with
    | min p => exact RedB.refl _
    | max p => exact RedB.refl _
    | disc p i =>
      have h := redB_box p (f i).2
      rw [← label_mins (f := f), ← label_maxes (f := f), ← down_maxes (X := colour f)] at h
      show RedB (label f (down (colour f) (.disc p i :: maxes _ _))) _
      rw [down_cons, label_append]
      exact h

/-- A picture that is read and drawn again reduces to itself. -/
theorem red_up_down (X : ι → Colour) (w : List (Slice ι)) : Red X (up X (down X w)) w := by
  induction w with
  | nil => exact Red.refl _ _
  | cons g w ih =>
    rw [down_cons, up_append]
    refine Red.append (u' := [g]) ?_ ih
    cases g with
    | min p => exact Red.refl _ _
    | max p => exact Red.refl _ _
    | disc p i =>
      have h := red_disc X p i
      rw [← up_mins (X := X)] at h
      exact up_cons (X := X) (.disc p i) _ ▸ h

/-- A labelled tangle is the labelled tangle of its picture. -/
theorem redB_undraw_draw {x : List (Slice ι)} (h : PlanarAlgebraB.Valid s a (label f x) b) :
    RedB (undraw f a b (draw (colour f) b x)) (label f x) := by
  rw [undraw, draw, down_append, down_mins, label_append, label_mins]
  have h₁ := redB_down (p := 0) (q := b) (q' := a) h (PlanarAlgebraB.nestCaps b)
    (Nat.zero_add b).symm (Nat.zero_add a).symm
  have h₂ := redB_zigzags (L := L) 0 b
  rw [PlanarAlgebraB.map_shift_zero] at h₁
  rw [Nat.zero_add] at h₂
  refine ((redB_down_up x).at _ _ (List.append_assoc _ _ _).symm rfl).trans
    ((h₁.at [] _ rfl rfl).trans (h₂.at (label f x) [] ?_ ?_)) <;> simp

/-- **Every planar tangle with labels is given by a list of slices.** -/
theorem exists_isDrawing_of_picture {n : ℕ} (hm : 2 * m = a + b) (T : Picture (colour f) (s, m))
    (e : ι ≃ Fin n) : ∃ (w : List (PlanarAlgebraB.Slice L)) (T' : Picture (colour f) (s, m)),
      PlanarAlgebraB.Valid s a w b ∧ IsDrawing f b w T' ∧ tangleClass T e = tangleClass T' e := by
  have hT : Valid (colour f) s 0 T.word (a + b) := hm ▸ T.valid
  have hw : PlanarAlgebraB.Valid s a
      (label f ((maxes a b).reverse ++ down (colour f) T.word)) b := by
    rw [label_append, label_maxes]
    exact valid_undraw hT
  have h : Red (colour f) (draw (colour f) b ((maxes a b).reverse ++ down (colour f) T.word))
      T.word := by
    refine (Red.at (red_up_down _ T.word) (mins 0 b) (maxes a b) ?_ rfl).trans
      ((Red.at (Red.up_list (valid_iff.1 hT).1 (p := 0) (q := 0) (q' := a + b) le_rfl (by omega)
        (mins 0 b)) [] (maxes a b) ?_ rfl).trans (Red.at (Red.zigzags _ a b) T.word [] ?_ ?_)) <;>
    simp [draw, up_append, up_maxes, sh_mins]
  have h₁ := (h 0 (a + b) (valid_iff.1 (valid_draw hw)).1).2.symm
  have hp := h₁.perm_discs
  refine ⟨_, ⟨_, hm ▸ valid_draw hw, hp.nodup_iff.1 T.nodup, fun i => hp.mem_iff.1 (T.mem i)⟩, hw,
    ⟨_, rfl, rfl⟩, (isotopic_iff_tangleClass_eq e).1 (isotopic_iff.2 ?_)⟩
  show IsoIn (colour f) 0 (2 * m) T.word (draw (colour f) b _)
  rwa [hm]

/-- Lists of slices with isotopic pictures give one labelled tangle. -/
theorem ofWord_eq_of_isotopic (hm : 2 * m = a + b) {x y : List (Slice ι)}
    (hx : PlanarAlgebraB.Valid s a (label f x) b) (hy : PlanarAlgebraB.Valid s a (label f y) b)
    {T T' : Picture (colour f) (s, m)} (hT : T.word = draw (colour f) b x)
    (hT' : T'.word = draw (colour f) b y) (h : Isotopic T T') :
    PlanarAlgebraB.TangleB.ofWord _ hx = PlanarAlgebraB.TangleB.ofWord _ hy := by
  have h₁ := isotopicB_undraw (f := f) hm h
  rw [hT, hT'] at h₁
  have h₂ : ∀ x, PlanarAlgebraB.Valid s a (label f x) b →
      PlanarAlgebraB.IsotopicB s a b (undraw f a b (draw (colour f) b x)) (label f x) :=
    fun x hx => redB_undraw_draw hx s a b (valid_undraw (valid_draw hx))
  exact ((h₂ x hx).symm.trans (h₁.trans (h₂ y hy))).ofWord_eq hx hy

/-- **Isotopy of labelled tangles is planar isotopy**: two lists of slices give one labelled tangle
exactly when they have drawings with the same labels which are equal in the planar operad. -/
theorem ofWord_eq_iff {w w' : List (PlanarAlgebraB.Slice L)} (hm : 2 * m = a + b)
    (hw : PlanarAlgebraB.Valid s a w b) (hw' : PlanarAlgebraB.Valid s a w' b) :
    PlanarAlgebraB.TangleB.ofWord w hw = PlanarAlgebraB.TangleB.ofWord w' hw' ↔
      ∃ (n : ℕ) (f : Fin n → Sigma L) (T T' : Picture (colour f) (s, m)),
        IsDrawing f b w T ∧ IsDrawing f b w' T' ∧
          tangleClass T (.refl _) = tangleClass T' (.refl _) := by
  constructor
  · intro h
    obtain ⟨n, f, T, x, hx, hT⟩ := exists_isDrawing hm hw
    obtain ⟨y, rfl, h₀⟩ := exists_isoIn_up (f := f) h hx
    have h₁ := isoIn_draw h₀
    rw [← hT] at h₁
    have hp := h₁.perm_discs
    refine ⟨n, f, T, ⟨draw (colour f) b y, hm ▸ valid_draw hw', hp.nodup_iff.1 T.nodup,
      fun i => hp.mem_iff.1 (T.mem i)⟩, ⟨x, hx, hT⟩, ⟨y, rfl, rfl⟩,
      (isotopic_iff_tangleClass_eq _).1 (isotopic_iff.2 ?_)⟩
    show IsoIn (colour f) 0 (2 * m) T.word (draw (colour f) b y)
    rwa [hm]
  · rintro ⟨n, f, T, T', ⟨x, rfl, hT⟩, ⟨y, rfl, hT'⟩, h⟩
    exact ofWord_eq_of_isotopic hm hw hw' hT hT' ((isotopic_iff_tangleClass_eq _).2 h)

end Main

end Checks.LabelledTangle
