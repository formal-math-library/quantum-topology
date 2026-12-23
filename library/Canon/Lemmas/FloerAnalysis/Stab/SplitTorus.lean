/-
The tori and generators of a stabilised diagram in the product piece.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.FloerAnalysis.Stab.ProductPiece

/-!
# Tori of a stabilised diagram

If the new families of curves are the images of the old ones under `e` together with one further
curve in `W`, the new torus is the glued product of the old torus and that curve, and the
generators of the stabilised diagram are those of the old one with the one new crossing added.

## Main results

* `FloerAnalysis.Stab.torus_cons`: the torus of a stabilised family.
* `FloerAnalysis.Stab.torus_snoc`: the new curve may be numbered first or last.
* `FloerAnalysis.Stab.torus_cons_inter`: the generators.
-/

open Set SymmetricProductSpace

open HeegaardFloer (torus)

namespace FloerAnalysis.Stab

universe u v

variable {S : Type u} [TopologicalSpace S] {S' : Type v} [TopologicalSpace S'] {d : ℕ}
  {e : OpenPartialHomeomorph S S'} {W : Set S'}

/-- Gluing the image of an ordered tuple is the image of the longer ordered tuple. -/
theorem gluePoint_mk (q : Fin d → S) (p : S') :
    gluePoint e (mk q, p) = mk (Fin.cons p (e ∘ q)) := by
  show appendPoint (SymmetricProductSpace.map e (mk q), p) = _
  rw [map_mk, appendPoint_mk]

/-- The torus of the family that consists of `A` and of the images of the sets `a k`. -/
theorem torus_cons (a : Fin d → Set S) (A : Set S') :
    torus (Fin.cons A fun k => e '' a k) = gluePoint e '' (torus a ×ˢ A) := by
  ext s
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hsucc : ∀ k : Fin d, ∃ x ∈ a k, e x = p k.succ := fun k => by simpa using hp k.succ
    choose q hq hqe using hsucc
    refine ⟨(mk q, p 0), ⟨⟨q, hq, rfl⟩, by simpa using hp 0⟩, ?_⟩
    rw [gluePoint_mk]
    congr 1
    funext i
    refine i.cases (by simp) fun k => ?_
    simp [hqe]
  · rintro ⟨⟨-, p⟩, ⟨⟨q, hq, rfl⟩, hp⟩, rfl⟩
    refine ⟨Fin.cons p (e ∘ q), fun i => ?_, (gluePoint_mk q p).symm⟩
    refine i.cases (by simpa using hp) fun k => ?_
    simpa using mem_image_of_mem e (hq k)

omit [TopologicalSpace S] in
/-- The torus does not depend on whether a further set is numbered first or last. -/
theorem torus_snoc (a : Fin d → Set S') (A : Set S') :
    torus (Fin.snoc a A) = torus (Fin.cons A a) := by
  ext s
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p ∘ (finRotate (d + 1)).symm, fun i => ?_, (mk_eq_mk_iff _ _).2
      ⟨finRotate (d + 1), funext fun i => by simp⟩⟩
    refine i.cases ?_ fun k => ?_
    · have h0 : (finRotate (d + 1)).symm 0 = Fin.last d := (Equiv.symm_apply_eq _).2 (by simp)
      simpa [h0, Function.comp_apply] using hp (Fin.last d)
    · have h0 : (finRotate (d + 1)).symm k.succ = k.castSucc :=
        (Equiv.symm_apply_eq _).2 (by simp [Fin.coeSucc_eq_succ])
      simpa [h0, Function.comp_apply, -finRotate_symm_apply] using hp k.castSucc
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p ∘ finRotate (d + 1), fun i => ?_, (mk_eq_mk_iff _ _).2
      ⟨(finRotate (d + 1)).symm, funext fun i => by simp⟩⟩
    refine i.lastCases ?_ fun k => ?_
    · simpa using hp 0
    · simpa [Fin.coeSucc_eq_succ] using hp k.succ

/-- The tuples of a torus of sets in the domain of `e` lie in the product piece with any point of
`W`. -/
theorem mem_piece_of_mem_torus {a : Fin d → Set S} (ha : ∀ k, a k ⊆ e.source)
    {x : SymmetricProductSpace S d} (hx : x ∈ torus a) {p : S'} (hp : p ∈ W) :
    (x, p) ∈ piece d e W := by
  obtain ⟨q, hq, rfl⟩ := hx
  refine ⟨fun y hy => ?_, hp⟩
  obtain ⟨k, rfl⟩ := mem_points_mk.1 hy
  exact ha k (hq k)

/-- The generators of the enlarged diagram are those of the old diagram with one crossing of the
new pair of sets added. -/
theorem torus_cons_inter_prod {a b : Fin d → Set S} {A B : Set S'}
    (h : Disjoint e.target W) (ha : ∀ k, a k ⊆ e.source) (hb : ∀ k, b k ⊆ e.source)
    (hA : A ⊆ W) (hB : B ⊆ W) :
    torus (Fin.cons A fun k => e '' a k) ∩ torus (Fin.cons B fun k => e '' b k) =
      gluePoint e '' ((torus a ∩ torus b) ×ˢ (A ∩ B)) := by
  rw [torus_cons, torus_cons, ← prod_inter_prod]
  refine (((injOn_gluePoint h).mono ?_).image_inter subset_union_left subset_union_right).symm
  rintro ⟨x, p⟩ (⟨hx, hp⟩ | ⟨hx, hp⟩)
  · exact mem_piece_of_mem_torus ha hx (hA hp)
  · exact mem_piece_of_mem_torus hb hx (hB hp)

/-- The generators of the stabilised diagram are those of the old diagram with the new crossing
added. -/
theorem torus_cons_inter {a b : Fin d → Set S} {A B : Set S'} {c : S'}
    (h : Disjoint e.target W) (ha : ∀ k, a k ⊆ e.source) (hb : ∀ k, b k ⊆ e.source)
    (hA : A ⊆ W) (hB : B ⊆ W) (hAB : A ∩ B = {c}) :
    torus (Fin.cons A fun k => e '' a k) ∩ torus (Fin.cons B fun k => e '' b k) =
      (fun x => gluePoint e (x, c)) '' (torus a ∩ torus b) := by
  rw [torus_cons_inter_prod h ha hb hA hB, hAB, prod_singleton, image_image]

end FloerAnalysis.Stab
