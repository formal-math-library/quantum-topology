import Canon.Topology.Homotopy.Basic
import Mathlib.Topology.UnitInterval

/-!
# The reduced cone of a based space

The cone with the interval based at `1`, and its inclusion at the end `0`.
-/

universe u

open CategoryTheory unitInterval

namespace PointedTopCat
/-- The reduced cone `CX = X ∧ I`, `I` based at `1`: `X × I / (X × {1} ∪ {x₀} × I)`, based at
the collapsed point; `Cf [x, s] = [f x, s]`.
Defined on all pointed topological spaces, not only the source's compactly generated weak
Hausdorff ones; the source's cone of a `D`-space `X` is `X ⋙ cone`, formed levelwise.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.8.
Catalogue: ht-def-homotopy-cofiber. -/
def cone : PointedTopCat.{u} ⥤ PointedTopCat.{u} where
  obj X := of (Quot fun p q : X.right × I ↦
    (p.1 = X.pt ∨ p.2 = 1) ∧ (q.1 = X.pt ∨ q.2 = 1)) (Quot.mk _ (X.pt, 1))
  map {X Y} f :=
    have hf : f.right.hom X.pt = Y.pt := ConcreteCategory.congr_hom (Under.w f) PUnit.unit
    have h (p : X.right × I) : p.1 = X.pt ∨ p.2 = 1 → f.right.hom p.1 = Y.pt ∨ p.2 = 1 :=
      fun hp ↦ hp.imp (fun e ↦ by rw [e, hf]) id
    Under.homMk (TopCat.ofHom ⟨Quot.map (Prod.map f.right.hom id) fun _ _ r ↦ ⟨h _ r.1, h _ r.2⟩,
      continuous_quot_map _ (f.right.hom.continuous.prodMap continuous_id)⟩)
      (by ext ⟨⟩; exact Quot.sound ⟨.inr rfl, .inr rfl⟩)
  map_id _ := by ext q; induction q using Quot.ind; rfl
  map_comp _ _ := by ext q; induction q using Quot.ind; rfl

/-- The cone inclusion `i : X → CX`, `x ↦ [x, 0]`, a natural based map.
The end `0` is a convention tied to basing `I` at `1`: `x ∧ 1` is the basepoint, so
`i(x) = x ∧ 0`.
See more: Mandell–May–Schwede–Shipley, Model categories of diagram spectra, Definition 6.8.
Catalogue: ht-def-homotopy-cofiber. -/
def coneInclusion : 𝟭 PointedTopCat.{u} ⟶ cone where
  app X := Under.homMk (TopCat.ofHom ⟨fun x => Quot.mk _ (x, 0),
      continuous_quot_mk.comp (continuous_id.prodMk continuous_const)⟩)
    (by ext ⟨⟩; exact Quot.sound ⟨.inl rfl, .inl rfl⟩)
  naturality _ _ _ := by ext; rfl
end PointedTopCat
