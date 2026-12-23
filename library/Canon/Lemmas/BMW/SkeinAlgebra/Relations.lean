/-
Kauffman's relations in the algebra of tangles of the source.
-/
import Canon.BMW.Algebra
import Canon.Lemmas.BMW.SkeinAlgebra
import Canon.Lemmas.FurtherNotions.UndirectedTangle.KauffmanRelations

/-!
# Relations between diagrams in the algebra of tangles modulo the skein relation

The algebra `BMWShortAlgebra.SkeinAlgebra` has two local relations: the skein relation for the two
crossings, and one for a curl.  This file states them for diagrams in rows and derives two more: the
relation for the opposite curl, and, for tangles with at least one end point on each line, the
relation that removes a free loop.

A free loop can be drawn on the right of all strands and above all other pieces of the diagram.
There the skein relation for the loop and the last strand turns it into two opposite curls and a
strand without curls.

## Main results

* `BMWShortAlgebra.SkeinAlgebra.class_curl_pos`: the relation for the opposite curl.
* `BMWShortAlgebra.SkeinAlgebra.class_loop`: the relation for a free loop.
-/

noncomputable section

open Diagram Diagram.Sliced
open KauffmanTangleAlgebra (inContext)
open FurtherNotions FurtherNotions.UndirectedTangle

namespace FurtherNotions.UndirectedTangle

variable {k m n : ℕ} {w w' : List (List Elementary)}

/-- Diagrams that differ by framed moves draw one tangle. -/
theorem SameFramed.ofRows_eq (h : SameFramed m n w w') (hw : IsSliced w m n)
    (hw' : IsSliced w' m n) : ofRows w hw = ofRows w' hw' := by
  obtain ⟨h, h', e⟩ := h
  exact congrArg (framedEquiv m n) (Quotient.sound e)

/-- A loop on the left of a strand may be drawn on its right. -/
theorem SameFramed.loop_strand :
    SameFramed 1 1 [[.max, .id], [.min, .id]] [[.id, .max], [.id, .min]] :=
  trans (w' := [[.max, .id], [.id, cross true], [cross true, .id], [.id, .min]])
    ((slideMin true).symm.inside [[.max, .id]] [] 0 0)
    ((slideMax true).inside [] [[.id, .min]] 0 0)

/-- A curl on the right of a strand, drawn with the crossing on top of the minimum. -/
theorem SameFramed.curl_min (p : Bool) : SameFramed 1 1
    [[.id, .max], [cross p, .id], [.id, .min]] [[.max, .id], [.id, cross !p], [.id, .min]] := by
  simpa using (turnMax p).inside [] [[.id, .min]] 0 0

/-- A strand with two maxima and two minima is a vertical strand. -/
theorem SameFramed.zig_zag :
    SameFramed 1 1 [[.id, .max], [.min, .id], [.max, .id], [.id, .min]] [] :=
  trans (w' := [[.max, .id], [.id, .min]]) (zig.inside [] [[.max, .id], [.id, .min]] 0 0) zag

/-- A loop between vertical strands is a diagram. -/
theorem isSliced_loop (a b : ℕ) : IsSliced [pad a b [.max], pad a b [.min]] (a + b) (a + b) :=
  isSliced_padded (L := [[.max], [.min]]) (b := 0) (t := 0) (by decide) a b

/-- A loop with strands on its right may be drawn on the right of all strands. -/
theorem SameFramed.loop_right (a b : ℕ) : SameFramed (a + b) (a + b)
    [pad a b [.max], pad a b [.min]] [pad (a + b) 0 [.max], pad (a + b) 0 [.min]] := by
  induction b generalizing a with
  | zero => exact .refl (isSliced_loop a 0)
  | succ b ih =>
    have h : SameFramed (a + 1 + b) (a + 1 + b) [pad a (b + 1) [.max], pad a (b + 1) [.min]]
        [pad (a + 1) b [.max], pad (a + 1) b [.min]] :=
      loop_strand.inside [] [] a b (by simp [pad, List.replicate_succ])
        (by simp [pad, List.replicate_succ']) rfl rfl
    have h' := h.trans (ih (a + 1))
    rw [Nat.add_right_comm a 1 b] at h'
    exact h'

/-- A loop on the right of all strands may be drawn above other rows. -/
theorem SameFramed.loop_top {u : List (List Elementary)} (h : IsSliced u k n) :
    SameFramed k n (u ++ [pad k 0 [.max], pad k 0 [.min]])
      ([pad n 0 [.max], pad n 0 [.min]] ++ u) := by
  induction u generalizing n with
  | nil =>
    obtain rfl : k = n := h
    exact .refl (isSliced_loop k 0)
  | cons s u ih =>
    obtain ⟨rfl, h⟩ := h
    have e₁ : SameFramed (simpleEnds s false + 2) (simpleEnds s true)
        [s, pad (simpleEnds s false) 0 [.max]]
        [pad (simpleEnds s true) 0 [.max], s ++ [.id, .id]] := by
      simpa [simpleEnds_append_row, pad, show simpleEnds [.max] true = 0 from rfl,
        show simpleEnds [.max] false = 2 from rfl] using exchange s [.max]
    have e₂ : SameFramed (simpleEnds s false) (simpleEnds s true + 2)
        [s ++ [.id, .id], pad (simpleEnds s false) 0 [.min]]
        [pad (simpleEnds s true) 0 [.min], s] := by
      simpa [simpleEnds_append_row, pad, show simpleEnds [.min] true = 2 from rfl,
        show simpleEnds [.min] false = 0 from rfl] using exchange s [.min]
    have hmin (a : ℕ) : IsSliced [pad a 0 [.min]] a (a + 2) :=
      isSliced_row (ends_pad _ _ _ _) (ends_pad _ _ _ _)
    have hmax (a : ℕ) : IsSliced [pad a 0 [.max]] (a + 2) a :=
      isSliced_row (ends_pad _ _ _ _) (ends_pad _ _ _ _)
    have e := trans ((refl (hmin _)).stack e₁) (e₂.stack (refl (hmax _)))
    exact trans ((ih h).stack (refl (isSliced_row rfl rfl))) ((refl h).stack e)

end FurtherNotions.UndirectedTangle

namespace BMWShortAlgebra.SkeinAlgebra

variable {R : Type*} [CommRing R] (l m : R) {n c d : ℕ} {w w' : List (List Elementary)}

/-- Words with as many ends may be exchanged in a diagram. -/
theorem isSliced_inContext {u v : List (List Elementary)} {a b : ℕ}
    (h : IsSliced (inContext u v a b w) n n) (hne : w ≠ []) (hw : IsSliced w c d)
    (hw' : IsSliced w' c d) : IsSliced (inContext u v a b w') n n := by
  obtain ⟨i, h, hv⟩ := TangleEval.isSliced_append.1 h
  obtain ⟨j, hu, h⟩ := TangleEval.isSliced_append.1 h
  obtain ⟨rfl, rfl⟩ := TangleEval.isSliced_unique (by simpa using hne) h (isSliced_padded hw a b)
  exact isSliced_stack (isSliced_stack hu (isSliced_padded hw' a b)) hv

/-- Diagrams of one tangle have one class. -/
theorem class_congr (e : SameFramed n n w w') (h : IsSliced w n n) (h' : IsSliced w' n n) :
    mk l m (ofRows w h) = mk l m (ofRows w' h') :=
  congrArg _ (e.ofRows_eq h h')

/-- Diagrams of one tangle in a region have one class. -/
theorem class_congr_inContext (u v : List (List Elementary)) (a b : ℕ) (e : SameFramed c d w w')
    (hne : w ≠ []) {x y : List (List Elementary)} (ex : x = inContext u v a b w)
    (ey : y = inContext u v a b w') (hx : IsSliced x n n) (hy : IsSliced y n n) :
    mk l m (ofRows x hx) = mk l m (ofRows y hy) := by
  subst ex ey
  obtain ⟨V, U, key⟩ := exists_plug e.1 hne hx
  rw [key _ e.1, key _ e.2.1, e.ofRows_eq e.1 e.2.1]

/-- The relations of the algebra hold between classes. -/
theorem mkAlgHom_eq {x y : MonoidAlgebra R (UndirectedTangle n n)} (h : SkeinRel R l m n x y) :
    RingQuot.mkAlgHom R (SkeinRel R l m n) x = RingQuot.mkAlgHom R (SkeinRel R l m n) y :=
  RingQuot.mkAlgHom_rel R h

/-- **The skein relation** between diagrams. -/
theorem class_skein (u v : List (List Elementary)) (a b : ℕ) {p q e i : List (List Elementary)}
    (ep : p = inContext u v a b [[.crossPos]]) (eq : q = inContext u v a b [[.crossNeg]])
    (ee : e = inContext u v a b [[.min], [.max]]) (ei : i = inContext u v a b [[.id, .id]])
    (hp : IsSliced p n n) (hq : IsSliced q n n) (he : IsSliced e n n) (hi : IsSliced i n n) :
    mk l m (ofRows p hp) + mk l m (ofRows q hq) =
      m • (mk l m (ofRows e he) + mk l m (ofRows i hi)) := by
  subst ep eq ee ei
  obtain ⟨V, U, key⟩ := exists_plug (a := 2) (b := 2) (by decide) (by simp) hp
  have h := mkAlgHom_eq l m ⟨_, _, .inl ⟨V, U, rfl, rfl⟩⟩
  rw [crossing_eq_ofRows, crossing_eq_ofRows, comp_cap_cup_eq_ofRows, strands_two_eq_ofRows] at h
  simp only [map_add, map_smul] at h
  rw [key _ (by decide), key _ (by decide), key _ (by decide), key _ (by decide)]
  exact h

/-- A minimum with a curl `crossNeg` is `l` times the minimum. -/
theorem class_curl_neg (u v : List (List Elementary)) (a b : ℕ) {x y : List (List Elementary)}
    (ex : x = inContext u v a b [[.crossNeg], [.min]]) (ey : y = inContext u v a b [[.min]])
    (hx : IsSliced x n n) (hy : IsSliced y n n) :
    mk l m (ofRows x hx) = l • mk l m (ofRows y hy) := by
  subst ex ey
  obtain ⟨V, U, key⟩ := exists_plug (a := 0) (b := 2) (by decide) (by simp) hy
  have h := mkAlgHom_eq l m ⟨_, _, .inr ⟨V, U, rfl, rfl⟩⟩
  rw [comp_cup_crossing_eq_ofRows, cup_eq_ofRows] at h
  simp only [map_smul] at h
  rw [key _ (by decide), key _ (by decide)]
  exact h

/-- A minimum with a curl `crossPos`, times `l`, is the minimum. -/
theorem class_curl_pos (u v : List (List Elementary)) (a b : ℕ) {x y : List (List Elementary)}
    (ex : x = inContext u v a b [[.crossPos], [.min]]) (ey : y = inContext u v a b [[.min]])
    (hx : IsSliced x n n) (hy : IsSliced y n n) :
    l • mk l m (ofRows x hx) = mk l m (ofRows y hy) := by
  have e : SameFramed 0 2 [[.crossPos], [.crossNeg], [.min]] [[.min]] :=
    (SameFramed.inv false).inside [] [[.min]] 0 0
  have h : IsSliced (inContext u v a b [[.crossPos], [.crossNeg], [.min]]) n n :=
    isSliced_inContext (ey ▸ hy) (by simp) e.2.1 e.1
  rw [← class_congr_inContext l m u v a b e (by simp) rfl ey h hy]
  exact (class_curl_neg l m (u ++ [pad a b [.crossPos]]) v a b (by simp [inContext])
    (by simp [ex, inContext]) _ _).symm

/-- A strand with a curl `crossPos` on its right is `l` times the strand. -/
theorem class_strand_pos {x y : List (List Elementary)} {a b : ℕ}
    (ex : x = inContext [] y a b [[.id, .max], [.crossPos, .id], [.id, .min]])
    (hx : IsSliced x n n) (hy : IsSliced y n n) :
    mk l m (ofRows x hx) = l • mk l m (ofRows y hy) := by
  have h (w : List (List Elementary)) (hw : IsSliced w 1 1) : IsSliced (inContext [] y a b w) n n :=
    isSliced_inContext (ex ▸ hx) (by simp) (c := 1) (d := 1) (by decide) hw
  rw [class_congr_inContext _ m [] y a b (SameFramed.curl_min true) (by simp) ex rfl hx
      (h _ (by decide)),
    ← class_congr_inContext _ m [] y a b SameFramed.zag (by simp) rfl (by simp [inContext])
      (h _ (by decide)) hy]
  exact class_curl_neg _ m [pad a b [.max, .id]] y (a + 1) b
    (by simp [inContext, pad, UndirectedTangle.cross, List.replicate_succ'])
    (by simp [inContext, pad, List.replicate_succ']) _ _

/-- A strand with a curl `crossNeg` on its right, times `l`, is the strand. -/
theorem class_strand_neg {x y : List (List Elementary)} {a b : ℕ}
    (ex : x = inContext [] y a b [[.id, .max], [.crossNeg, .id], [.id, .min]])
    (hx : IsSliced x n n) (hy : IsSliced y n n) :
    l • mk l m (ofRows x hx) = mk l m (ofRows y hy) := by
  have h (w : List (List Elementary)) (hw : IsSliced w 1 1) : IsSliced (inContext [] y a b w) n n :=
    isSliced_inContext (ex ▸ hx) (by simp) (c := 1) (d := 1) (by decide) hw
  rw [class_congr_inContext _ m [] y a b (SameFramed.curl_min false) (by simp) ex rfl hx
      (h _ (by decide)),
    ← class_congr_inContext _ m [] y a b SameFramed.zag (by simp) rfl (by simp [inContext])
      (h _ (by decide)) hy]
  exact class_curl_pos _ m [pad a b [.max, .id]] y (a + 1) b
    (by simp [inContext, pad, UndirectedTangle.cross, List.replicate_succ'])
    (by simp [inContext, pad, List.replicate_succ']) _ _

/-- **A free loop is the scalar `δ = (l + l⁻¹) / m - 1`**, for tangles with at least one end point
on each line. -/
theorem class_loop (l m : Rˣ) (u v : List (List Elementary)) (a b : ℕ)
    {x y : List (List Elementary)} (ex : x = inContext u v a b [[.max], [.min]])
    (ey : y = inContext u v a b []) (hx : IsSliced x (n + 1) (n + 1))
    (hy : IsSliced y (n + 1) (n + 1)) :
    mk (l : R) m (ofRows x hx) = BMWAlgebraB.delta l m • mk (l : R) m (ofRows y hy) := by
  have h (w : List (List Elementary)) (hw : IsSliced w 1 1) :
      IsSliced (inContext [] y n 0 w) (n + 1) (n + 1) :=
    isSliced_stack (isSliced_padded hw n 0) hy
  have e : SameFramed (n + 1) (n + 1) x (inContext [] y n 0 [[.id, .max], [.id, .min]]) := by
    obtain ⟨i, h, hv⟩ := TangleEval.isSliced_append.1 (ex ▸ hx)
    obtain ⟨j, hu, h⟩ := TangleEval.isSliced_append.1 h
    obtain ⟨rfl, rfl⟩ := TangleEval.isSliced_unique (by simp) h (isSliced_loop a b)
    have h₁ := (SameFramed.refl hv).stack (((SameFramed.loop_right a b).stack (.refl hu)).trans
      (SameFramed.loop_top hu))
    simpa [ex, ey, inContext, pad, List.replicate_succ'] using h₁
  rw [class_congr _ _ e hx e.2.1]
  have hn := class_strand_neg (l : R) m (x := inContext [] y n 0 [[.id, .max], [.crossNeg, .id],
    [.id, .min]]) rfl (h _ (by decide)) hy
  have hE := class_congr_inContext (l : R) m [] y n 0 SameFramed.zig_zag (by simp) rfl
    (by simp [inContext]) (h _ (by decide)) hy
  have hI := class_congr_inContext (l : R) m [] y n 0 (c := 1) (d := 1)
    (w := [[.id, .max], [.id, .id, .id], [.id, .min]]) (w' := [[.id, .max], [.id, .min]])
    ((SameFramed.strands 3).inside [[.id, .max]] [[.id, .min]] 0 0) (by simp) rfl rfl
    (h _ (by decide)) e.2.1
  have key := class_skein (l : R) m [pad n 0 [.id, .max]] (pad n 0 [.id, .min] :: y) n 1
    (p := inContext [] y n 0 [[.id, .max], [.crossPos, .id], [.id, .min]])
    (q := inContext [] y n 0 [[.id, .max], [.crossNeg, .id], [.id, .min]])
    (e := inContext [] y n 0 [[.id, .max], [.min, .id], [.max, .id], [.id, .min]])
    (i := inContext [] y n 0 [[.id, .max], [.id, .id, .id], [.id, .min]])
    (by simp [inContext, pad]) (by simp [inContext, pad]) (by simp [inContext, pad])
    (by simp [inContext, pad]) (h _ (by decide)) (h _ (by decide)) (h _ (by decide))
    (h _ (by decide))
  rw [class_strand_pos (l : R) m rfl _ hy, hE, hI] at key
  have hq := congrArg (((l⁻¹ : Rˣ) : R) • ·) hn
  have hm := congrArg (((m⁻¹ : Rˣ) : R) • ·) key
  simp only [smul_smul, Units.inv_mul, one_smul] at hq hm
  rw [hq] at hm
  rw [eq_sub_of_add_eq' hm.symm, BMWAlgebraB.delta]
  module

end BMWShortAlgebra.SkeinAlgebra
