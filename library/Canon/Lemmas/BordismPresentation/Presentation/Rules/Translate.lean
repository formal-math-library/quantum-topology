/-
Pieces translated by diffeomorphisms of their ends.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Pieces

/-!
# Translated pieces

A piece is translated into another by orientation-preserving diffeomorphisms of the two ends
when they conjugate the classes, the indices agree and the circles go to the same circles.  This
is the hypothesis of naturality in the rules of surgery, as a relation between pieces.

## Main definitions

* `BordismPresentation.Surgery.Piece.IsTranslate f hf g hg p q`: the relation.

## Main results

* `Piece.IsTranslate.refl`, `Piece.IsTranslate.symm`, `Piece.IsTranslate.trans`: the laws.
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery

variable {L M L' M' L'' M'' : ClosedOrientedManifold 2}

/-- The piece `p` is translated into `q` by the diffeomorphisms `f` and `g` of the ends. -/
structure Piece.IsTranslate {x : L ⟶ M} {x' : L' ⟶ M'}
    (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier) (hf : L.orientation.Preserves L'.orientation f)
    (g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier) (hg : M.orientation.Preserves M'.orientation g)
    (p : Piece x) (q : Piece x') : Prop where
  /-- The classes are conjugate. -/
  comm : x ≫ Hom.ofDiffeo g hg = Hom.ofDiffeo f hf ≫ x'
  /-- The indices agree. -/
  index_eq : p.index = q.index
  /-- The incoming circle goes to the incoming circle. -/
  inCircle : Option.Rel SameCircle (p.inCircle.map (f.toHomeomorph : C(L.carrier, L'.carrier)).comp)
    q.inCircle
  /-- The outgoing circle goes to the outgoing circle. -/
  outCircle :
    Option.Rel SameCircle (p.outCircle.map (g.toHomeomorph : C(M.carrier, M'.carrier)).comp)
      q.outCircle

section Circles

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- An optional circle is the same as itself. -/
theorem rel_refl (s : Option C(Circle, X)) :
    Option.Rel SameCircle (s.map (ContinuousMap.id X).comp) s := by
  cases s with
  | none => exact .none
  | some a => exact .some (SameCircle.refl a)

/-- Circles carried back by the inverse homeomorphism. -/
theorem rel_symm (F : X ≃ₜ Y) {s : Option C(Circle, X)} {t : Option C(Circle, Y)}
    (h : Option.Rel SameCircle (s.map (F : C(X, Y)).comp) t) :
    Option.Rel SameCircle (t.map (F.symm : C(Y, X)).comp) s := by
  cases s with
  | none => cases t with
    | none => exact .none
    | some b => exact nomatch h
  | some a => cases t with
    | none => exact nomatch h
    | some b =>
      obtain ⟨h⟩ := h
      refine .some ?_
      have h' := h.symm.map (F.symm : C(Y, X))
      rwa [← ContinuousMap.comp_assoc, Homeomorph.symm_comp_toContinuousMap,
        ContinuousMap.id_comp] at h'

/-- Circles carried by two maps in succession. -/
theorem rel_trans (F : C(X, Y)) (G : C(Y, Z)) {s : Option C(Circle, X)}
    {t : Option C(Circle, Y)} {r : Option C(Circle, Z)}
    (h : Option.Rel SameCircle (s.map F.comp) t) (h' : Option.Rel SameCircle (t.map G.comp) r) :
    Option.Rel SameCircle (s.map (G.comp F).comp) r := by
  cases s with
  | none => cases t with
    | none => exact h'
    | some b => exact nomatch h
  | some a => cases t with
    | none => exact nomatch h
    | some b => cases r with
      | none => exact nomatch h'
      | some c =>
        obtain ⟨h⟩ := h
        obtain ⟨h'⟩ := h'
        refine .some ?_
        rw [ContinuousMap.comp_assoc]
        exact (h.map G).trans h'

end Circles

/-- Classes of diffeomorphisms compose, in the category of closed surfaces. -/
theorem ofDiffeo_comp (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier)
    (hf : L.orientation.Preserves L'.orientation f)
    (f' : L'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L''.carrier)
    (hf' : L'.orientation.Preserves L''.orientation f') :
    CategoryStruct.comp (X := L) (Y := L') (Z := L'') (Hom.ofDiffeo f hf) (Hom.ofDiffeo f' hf') =
      Hom.ofDiffeo (f.trans f') (preserves_trans hf hf') :=
  Hom.ofDiffeo_comp_ofDiffeo f hf f' hf'

namespace Piece.IsTranslate

/-- A piece is translated into itself by the identities. -/
theorem refl {x : L ⟶ M} (p : Piece x) :
    p.IsTranslate (Diffeomorph.refl (𝓡 2) L.carrier ∞) (preserves_refl L)
      (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M) p where
  comm := (Category.comp_id x).trans (Category.id_comp x).symm
  index_eq := rfl
  inCircle := rel_refl _
  outCircle := rel_refl _

variable {x : L ⟶ M} {x' : L' ⟶ M'} {x'' : L'' ⟶ M''} {p : Piece x} {q : Piece x'}
  {r : Piece x''}
  {f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier} {hf : L.orientation.Preserves L'.orientation f}
  {g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier} {hg : M.orientation.Preserves M'.orientation g}
  {f' : L'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L''.carrier}
  {hf' : L'.orientation.Preserves L''.orientation f'}
  {g' : M'.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M''.carrier}
  {hg' : M'.orientation.Preserves M''.orientation g'}

/-- A translation is undone by the inverse diffeomorphisms. -/
theorem symm (h : p.IsTranslate f hf g hg q) :
    q.IsTranslate f.symm (preserves_symm f hf) g.symm (preserves_symm g hg) p where
  comm := ((ClosedOrientedManifold.isoOfDiffeo g hg).comp_inv_eq).2
    (((ClosedOrientedManifold.isoOfDiffeo f hf).eq_inv_comp).2 h.comm.symm ▸
      (Category.assoc _ _ _).symm)
  index_eq := h.index_eq.symm
  inCircle := rel_symm _ h.inCircle
  outCircle := rel_symm _ h.outCircle

/-- Translations compose. -/
theorem trans (h : p.IsTranslate f hf g hg q) (h' : q.IsTranslate f' hf' g' hg' r) :
    p.IsTranslate (f.trans f') (preserves_trans hf hf') (g.trans g') (preserves_trans hg hg') r
      where
  comm := by
    rw [← ofDiffeo_comp g hg g' hg', ← ofDiffeo_comp f hf f' hf', ← Category.assoc, h.comm,
      Category.assoc, h'.comm, Category.assoc]
  index_eq := h.index_eq.trans h'.index_eq
  inCircle := rel_trans _ _ h.inCircle h'.inCircle
  outCircle := rel_trans _ _ h.outCircle h'.outCircle

end Piece.IsTranslate

end BordismPresentation.Surgery
