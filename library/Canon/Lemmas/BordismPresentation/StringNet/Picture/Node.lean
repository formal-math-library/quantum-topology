/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.BordismPresentation.StringNet.Picture.Read

/-!
# Single nodes of planar pictures

A node is a planar picture by itself, and the value of a picture with a node more between its legs
is the value with the value of the node inserted.

## Main results

* `LetterPairing.IsPicture.node`: a single node.
* `LetterPairing.IsPicture.insertNode`: a node put between the legs.
-/

namespace BordismPresentation.StringNets

open CategoryTheory MonoidalCategory Autonomous

universe w v u z t

variable {ι : Type w} {κ : Type z} {ν : Type t} {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {o : ι → C} {flip : ι → ι}

namespace LetterPairing

variable {P : LetterPairing o flip} {N : ν → List (ι × κ)}
  {f : ∀ v, listObj o [] ⟶ listObj o ((N v).map Prod.fst)} {s : Multiset ν} {L L' : List ι}
  {c : listObj o [] ⟶ listObj o L}

namespace IsPicture

/-- Parallel strands with different keys. -/
theorem arcs (hP : P.IsCyclic) : ∀ (X : List (ι × κ)), (X.map Prod.snd).Nodup →
    P.IsPicture N f 0 (revKeyed flip X ++ X) (revFlip flip (X.map Prod.fst) ++ X.map Prod.fst)
      (P.cup (X.map Prod.fst))
  | [], _ => .nil
  | x :: X, hX => by
    obtain ⟨hx, hX⟩ := List.nodup_cons.1 hX
    have h := (arcs hP X hX).insertAt (L' := revFlip flip ((x :: X).map Prod.fst) ++
        (x :: X).map Prod.fst) hP (.arc (P := P) (N := N) (f := f) x.1 x.2)
      (Multiset.disjoint_right.2 (by simpa [pictureKeys] using hx)) (by simp)
      (by simp [revFlip])
    refine h.congr (by simp) (by simp [revKeyed_cons]) rfl ?_
    simp only [castIso_refl, Iso.refl_hom, Category.comp_id]
    refine congrArg (P.cup (X.map Prod.fst) ≫ ·) ?_
    refine eq_of_heq (inWord_heq _ _ ?_ ?_ ?_ ?_ _ _ _ _ _) <;> simp

/-- A single node. -/
theorem node (hP : P.IsCyclic) (v : ν) (hv : ((N v).map Prod.snd).Nodup) :
    P.IsPicture N f {v} (N v) ((N v).map Prod.fst) (f v) := by
  have e : (N v ++ []).map Prod.fst = (N v).map Prod.fst := by simp
  have h := ((arcs (N := N) (f := f) hP (N v) hv).congr (l' := revKeyed flip (N v ++ []) ++ N v)
    rfl (by simp) rfl rfl).join (P := P) (N := N) (f := f) (v := v) (U := [])
      (V := N v) (L' := (N v).map Prod.fst) rfl (by simp) rfl
  refine h.congr rfl rfl rfl ?_
  simp only [castIso_refl, Iso.refl_hom, Category.comp_id]
  rw [comp_close hP (by rw [e]), P.bend_cup' e]
  simp [turnNode, turn_nil]

/-- A node put between the legs. -/
theorem insertNode (hP : P.IsCyclic) {A B : List (ι × κ)} (hF : P.IsPicture N f s (A ++ B) L c)
    (v : ν) (hv : ((N v).map Prod.snd).Nodup)
    (hd : ∀ k ∈ (N v).map Prod.snd, k ∉ pictureKeys N s (A ++ B))
    (h : L = A.map Prod.fst ++ ([] ++ B.map Prod.fst))
    (h' : L' = A.map Prod.fst ++ ((N v).map Prod.fst ++ B.map Prod.fst)) :
    P.IsPicture N f (v ::ₘ s) (A ++ (N v ++ B)) L'
      (c ≫ inWord (A.map Prod.fst) (B.map Prod.fst) h h' (f v)) := by
  refine (hF.insertAt hP (node hP v hv) (Multiset.disjoint_right.2 @fun k hk =>
    hd k (by simpa [pictureKeys] using hk)) h h').congr (by rw [add_comm, Multiset.singleton_add])
      rfl rfl (by simp)

end IsPicture

end LetterPairing

end BordismPresentation.StringNets
