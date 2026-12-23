/-
Morphisms into one coordinate that differ by a move along a row path.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.RowPaths
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Generators

/-!
# Moves along row paths

Two morphisms from planes into one coordinate are row related when one is the other moved along a
row path. As row paths with the same ends are homotopic, a morphism is row related to at most one
morphism over a given morphism of planes. This makes row related morphisms comparable.

## Main definitions

* `PlaneCoordinates.RowEq`: morphisms that differ by a move along a row path.
* `FactorizationHomology.Bridge.familyPath`: the path of a tame family between named ends.

## Main results

* `PlaneCoordinates.RowEq.eq_of_base`: uniqueness.
* `PlaneCoordinates.RowEq.iso_eq`: maps put after row related morphisms are determined.
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {k l m n : ℕ}

/-- The path of a tame family, between named ends. -/
def familyPath {H : I → PlanesEmbedding m n} (hH : IsTame H) {a b : planes.{w} m ⟶ planes.{w} n}
    (h0 : a = (H 0).toHom) (h1 : b = (H 1).toHom) : Path a b :=
  (tamePath hH).cast h0 h1

theorem familyPath_apply {H : I → PlanesEmbedding m n} (hH : IsTame H)
    {a b : planes.{w} m ⟶ planes.{w} n} (h0 : a = (H 0).toHom) (h1 : b = (H 1).toHom) (t : I) :
    familyPath hH h0 h1 t = (H t).toHom :=
  rfl

namespace PlaneCoordinates

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A]
  {K : PlaneCoordinates F A} {x : Fin l → A} {a b : A}

/-- The second morphism is the first moved along a row path. -/
def RowEq (f g : K.pt l x ⟶ K.val a) : Prop :=
  ∃ (e : planes.{w} l ⟶ planes.{w} 1) (p : Path (Hom.base f) e),
    IsRowPath p ∧ Elements.move f p = g

namespace RowEq

variable {f g h : K.pt l x ⟶ K.val a}

theorem of_move {e : planes.{w} l ⟶ planes.{w} 1} (p : Path (Hom.base f) e) (hp : IsRowPath p)
    (hg : Elements.move f p = g) : RowEq f g :=
  ⟨e, p, hp, hg⟩

/-- A morphism moved along a tame family of embeddings in a row is row related to it. -/
theorem of_family {H : I → PlanesEmbedding l 1} (hA : ∀ t, IsAxial (H t)) (hH : IsTame H)
    {e : planes.{w} l ⟶ planes.{w} 1} (p : Path (Hom.base f) e) (hp : ∀ t, p t = (H t).toHom) :
    RowEq f (Elements.move f p) :=
  of_move p ⟨H, hH, hA, hp⟩ rfl

/-- A morphism into one plane moved along a tame family in a row, read on the coordinate. -/
theorem of_move_comp {y : Fin 1 → A} (m : K.pt l x ⟶ K.pt 1 y) {e : planes.{w} l ⟶ planes.{w} 1}
    (γ : Path (Hom.base m) e) (h : y 0 = a) {H : I → PlanesEmbedding l 1} (hH : IsTame H)
    (hA : ∀ t, IsAxial (H t)) (hγ : ∀ t, γ t = (H t).toHom) :
    RowEq (m ≫ K.πTo y 0 h) (Elements.move m γ ≫ K.πTo y 0 h) := by
  refine of_move (pathPostcomp hC γ (Hom.base (K.πTo y 0 h)) rfl rfl) ⟨H, hH, hA, fun t => ?_⟩
    (move_comp m _ γ).symm
  show γ t ≫ Hom.base (K.πTo y 0 h) = _
  rw [hγ, K.πTo_base, planeProj_zero, Category.comp_id]

theorem trans : RowEq f g → RowEq g h → RowEq f h := by
  rintro ⟨e, p, hp, rfl⟩ ⟨e', q, hq, rfl⟩
  exact of_move (p.trans q) (hp.trans hq) (move_trans f p q).symm

/-- A morphism is row related to at most one morphism over a given one. -/
theorem eq_of_base {g' : K.pt l x ⟶ K.val a} (h₁ : RowEq f g) (h₂ : RowEq f g')
    (hb : Hom.base g = Hom.base g') : g = g' := by
  obtain ⟨e, p, hp, rfl⟩ := h₁
  obtain ⟨e', q, hq, rfl⟩ := h₂
  obtain rfl : e = e' := hb
  exact move_congr_class f (hp.pathClass_eq hq)

/-- Row related morphisms stay so after a map of the coordinate. -/
theorem comp_lift (h₁ : RowEq f g) (φ : a ⟶ b) :
    RowEq (f ≫ Elements.lift (K.one.map φ)) (g ≫ Elements.lift (K.one.map φ)) := by
  obtain ⟨e, p, ⟨H, hH, hA, hp⟩, rfl⟩ := h₁
  refine of_move (pathPostcomp hC p (𝟙 _) rfl rfl) ⟨H, hH, hA, fun t => ?_⟩
    (move_comp f _ p).symm
  exact (Category.comp_id _).trans (hp t)

/-- Row related morphisms stay so after a morphism of planes in a row. -/
theorem precomp {z : Fin k → A} (e : K.pt k z ⟶ K.pt l x) {E : PlanesEmbedding k l}
    (he : Hom.base e = E.toHom) (hE : IsAxial E) (h₁ : RowEq f g) : RowEq (e ≫ f) (e ≫ g) := by
  obtain ⟨e', p, hp, rfl⟩ := h₁
  refine of_move (pathPrecomp hC (Hom.base e) p rfl rfl) (hp.precomp hE _ fun t => ?_)
    (comp_move e f p).symm
  show Hom.base e ≫ p t = _
  rw [he]

theorem isIso_fibre [IsIso (Hom.fibre f)] (h₁ : RowEq f g) : IsIso (Hom.fibre g) := by
  obtain ⟨_, p, -, rfl⟩ := h₁
  exact DiskFunctor.Elements.isIso_fibre_move f p

/-- Two maps that bring a morphism to be row related to a given one agree. -/
theorem iso_eq [K.one.Full] [K.one.Faithful] {f : K.pt l x ⟶ K.val b} [IsIso (Hom.fibre f)]
    {φ ψ : a ≅ b} (h₁ : RowEq f (g ≫ Elements.lift (K.one.map φ.hom)))
    (h₂ : RowEq f (g ≫ Elements.lift (K.one.map ψ.hom))) : φ = ψ := by
  have hb : Hom.base (g ≫ Elements.lift (K.one.map φ.hom)) =
      Hom.base (g ≫ Elements.lift (K.one.map ψ.hom)) := rfl
  have e := h₁.eq_of_base h₂ hb
  have hh := h₁.isIso_fibre
  have : IsIso (Hom.fibre g) := by
    rw [Elements.comp_lift] at hh
    exact IsIso.of_isIso_comp_right (Hom.fibre g) (K.one.map φ.hom)
  exact Iso.ext (K.one.map_injective (Elements.lift_cancel g e))

end RowEq

end PlaneCoordinates

end FactorizationHomology.Bridge

end
