/-
Natural morphisms into one coordinate.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.RowPaths
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.StripCells

/-!
# Natural morphisms into one coordinate

Two natural families of invertible morphisms over one morphism of planes differ by a natural
automorphism of their functor.

## Main definitions

* `PlaneCoordinates.IsNaturalHom`: natural families of morphisms into one coordinate.

## Main results

* `PlaneCoordinates.IsNaturalHom.exists_auto`.
-/

universe vA uA v u w

open CategoryTheory MonoidalCategory Canon InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w} false)
    (Surface.continuous_comp.{w} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w} false) (Surface.continuous_comp.{w} false) → Prop}
  {F : DiskFunctor.{v, u} hC P} {A : Type uA} [Category.{vA} A]
  {K : PlaneCoordinates F A} {l n : ℕ}

namespace PlaneCoordinates

/-- A family of morphisms into one coordinate, natural in the variables. -/
def IsNaturalHom (G : (Fin l → A) ⥤ A) (m : ∀ x, K.pt l x ⟶ K.val (G.obj x)) : Prop :=
  ∀ {x y : Fin l → A} (φ : x ⟶ y),
    Elements.lift ((K.mult l).map φ) ≫ m y = m x ≫ Elements.lift (K.one.map (G.map φ))

variable {G G' : (Fin l → A) ⥤ A} {m m' : ∀ x, K.pt l x ⟶ K.val (G.obj x)}

theorem isNaturalHom_ofNatIso {f : planes.{w} l ⟶ planes.{w} 1}
    (e : K.mult l ⋙ F.app (X := K.planesObj l) (Y := K.planesObj 1) f ≅ G ⋙ K.one) :
    K.IsNaturalHom G (K.ofNatIso e) :=
  K.lift_comp_ofNatIso e

theorem isNaturalHom_π (i : Fin l) :
    K.IsNaturalHom (Pi.eval _ i) fun x => K.π x i :=
  fun φ => K.lift_comp_π φ i

/-- Two natural families of invertible morphisms over one morphism differ by a natural
automorphism. -/
theorem IsNaturalHom.exists_auto [K.one.Full] [K.one.Faithful] (hm : K.IsNaturalHom G m)
    (hm' : K.IsNaturalHom G m') [∀ x, IsIso (Hom.fibre (m x))] [∀ x, IsIso (Hom.fibre (m' x))]
    (hb : ∀ x, Hom.base (m x) = Hom.base (m' x)) :
    ∃ φ : G ≅ G, ∀ x, m' x = m x ≫ Elements.lift (K.one.map (φ.hom.app x)) := by
  have h : ∀ x, ∃ ψ : G.obj x ≅ G.obj x, m' x = m x ≫ Elements.lift (K.one.map ψ.hom) := by
    intro x
    have hx := hb x
    have ha₀ := ‹∀ x, IsIso (Hom.fibre (m x))› x
    have ha₁ := ‹∀ x, IsIso (Hom.fibre (m' x))› x
    revert hx ha₀ ha₁
    rcases m x with ⟨f, a⟩
    rcases m' x with ⟨f', a'⟩
    intro hx ha ha'
    dsimp only at hx
    subst hx
    refine ⟨(Functor.FullyFaithful.ofFullyFaithful K.one).preimageIso
      ((@asIso _ _ _ _ a ha).symm ≪≫ @asIso _ _ _ _ a' ha'), ?_⟩
    rw [DiskFunctor.Elements.comp_lift]
    refine congrArg (Hom.mk f) ?_
    simp
  choose ψ hψ using h
  refine ⟨NatIso.ofComponents ψ fun {x y} φ => K.one.map_injective ?_, hψ⟩
  have := ‹∀ x, IsIso (Hom.fibre (m x))› x
  refine Elements.lift_cancel (m x) ?_
  have e := hm' φ
  rw [hψ, hψ, ← Category.assoc, hm φ] at e
  simpa [lift_comp_lift] using e

end PlaneCoordinates

end FactorizationHomology.Bridge

end
