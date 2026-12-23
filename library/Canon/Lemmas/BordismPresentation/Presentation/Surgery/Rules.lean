/-
Rules for the values of diffeomorphisms and of elementary pieces.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Surgery.Pieces

/-!
# Rules of surgery

Values in a category for the closed oriented surfaces, for the classes of diffeomorphisms and for
the elementary pieces, subject to naturality, the exchange of two handles which do not meet and
the cancellation of two handles which meet once.  These replace the relations which Juhász lists
for topological field theories defined through surgery; since pieces are classes of bordisms and
their circles are taken up to homotopy, no isotopy enters.

## Main definitions

* `BordismPresentation.Surgery.Rules D`: such values.

## Main results

* `BordismPresentation.Surgery.Rules.el_congr`: the value of a piece depends only on the class,
  the index and the circles up to homotopy and reversal.
-/

open scoped Manifold ContDiff
open CategoryTheory BordismB

noncomputable section

namespace BordismPresentation.Surgery

universe v u

variable (D : Type u) [Category.{v} D]

/-- Values in `D` for closed oriented surfaces, for the classes of diffeomorphisms and for the
elementary pieces, natural in diffeomorphisms, compatible with the exchange of two handles which
do not meet and with the cancellation of two handles which meet once. -/
structure Rules where
  /-- The value of a closed surface. -/
  obj : ClosedOrientedManifold 2 → D
  /-- The value of the class of a diffeomorphism. -/
  map : ∀ {L M : ClosedOrientedManifold 2} (x : L ⟶ M), Generation.diffeoClasses 2 x →
    (obj L ⟶ obj M)
  /-- The value of an elementary piece. -/
  el : ∀ {L M : ClosedOrientedManifold 2} {x : L ⟶ M}, Piece x → (obj L ⟶ obj M)
  /-- Identities go to identities. -/
  map_id : ∀ L, map (𝟙 L) ((Generation.diffeoClasses 2).id_mem L) = 𝟙 (obj L)
  /-- The values of diffeomorphisms compose. -/
  map_comp : ∀ {L M N : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ N}
    (hx : Generation.diffeoClasses 2 x) (hy : Generation.diffeoClasses 2 y),
    map (x ≫ y) ((Generation.diffeoClasses 2).comp_mem x y hx hy) = map x hx ≫ map y hy
  /-- Values of pieces are natural in diffeomorphisms of the two surfaces. -/
  natural : ∀ {L M L' M' : ClosedOrientedManifold 2} {x : L ⟶ M} {x' : L' ⟶ M'}
    (f : L.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ L'.carrier) (hf : L.orientation.Preserves L'.orientation f)
    (g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier) (hg : M.orientation.Preserves M'.orientation g)
    (p : Piece x) (q : Piece x'),
    x ≫ Hom.ofDiffeo g hg = Hom.ofDiffeo f hf ≫ x' → p.index = q.index →
    Option.Rel SameCircle (p.inCircle.map (f.toHomeomorph : C(L.carrier, L'.carrier)).comp)
      q.inCircle →
    Option.Rel SameCircle (p.outCircle.map (g.toHomeomorph : C(M.carrier, M'.carrier)).comp)
      q.outCircle →
    el p ≫ map _ (Generation.diffeoClasses.ofDiffeo g hg) =
      map _ (Generation.diffeoClasses.ofDiffeo f hf) ≫ el q
  /-- Two handles which do not meet may be attached in either order. -/
  exchange : ∀ {L M M' N : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ N} {x' : L ⟶ M'}
    {y' : M' ⟶ N} (p : Piece x) (q : Piece y) (q' : Piece x') (p' : Piece y'),
    x ≫ y = x' ≫ y' → p.index = p'.index → q.index = q'.index →
    Carried y p.outCircle p'.outCircle → Carried y' q'.outCircle q.outCircle →
    Carried x q'.inCircle q.inCircle → Carried x' p.inCircle p'.inCircle →
    Apart p.outCircle q.inCircle → Apart q'.outCircle p'.inCircle →
    Apart p'.outCircle q.outCircle → Apart p.inCircle q'.inCircle →
    el p ≫ el q = el q' ≫ el p'
  /-- Two handles of consecutive indices which meet once cancel. -/
  cancel : ∀ {L M N : ClosedOrientedManifold 2} {x : L ⟶ M} {y : M ⟶ N} (p : Piece x)
    (q : Piece y) (hxy : Generation.diffeoClasses 2 (x ≫ y)),
    q.index = p.index + 1 → CrossesOnce p.outCircle q.inCircle →
    el p ≫ el q = map _ hxy

namespace Rules

variable {D} (R : Rules D) {L M : ClosedOrientedManifold 2}

/-- The value of the class of the identity diffeomorphism. -/
theorem map_ofDiffeo_refl (L : ClosedOrientedManifold 2)
    (h : L.orientation.Preserves L.orientation (Diffeomorph.refl (𝓡 2) L.carrier ∞)) :
    R.map _ (Generation.diffeoClasses.ofDiffeo _ h) = 𝟙 (R.obj L) :=
  R.map_id L

/-- The values of pieces on one class with one index and the same circles agree. -/
theorem el_congr {x : L ⟶ M} (p q : Piece x) (hi : p.index = q.index)
    (hin : Option.Rel SameCircle p.inCircle q.inCircle)
    (hout : Option.Rel SameCircle p.outCircle q.outCircle) : R.el p = R.el q := by
  have h := R.natural (Diffeomorph.refl (𝓡 2) L.carrier ∞) (preserves_refl L)
    (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M) p q
    ((Category.comp_id x).trans (Category.id_comp x).symm) hi
    (by cases hp : p.inCircle <;> rw [hp] at hin <;> exact hin)
    (by cases hp : p.outCircle <;> rw [hp] at hout <;> exact hout)
  rwa [R.map_ofDiffeo_refl, R.map_ofDiffeo_refl, Category.comp_id, Category.id_comp] at h

end Rules

end BordismPresentation.Surgery
