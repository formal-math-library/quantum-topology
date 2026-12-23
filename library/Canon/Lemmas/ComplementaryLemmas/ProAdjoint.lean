import Canon.AlgebraicGeometry.Perverse.SingularSupport

/-!
# Pro-left adjoints of right adjoints

A functor with a left adjoint has a pro-left adjoint, which is the left adjoint followed by the
constant pro-objects.
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace ComplementaryLemmas.ProAdjoint

universe v₁ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₁} B] {L : B ⥤ A} {G : A ⥤ B}
  (adj : L ⊣ G)

/-- `Hom(L b, -) ≅ Hom(b, G -)`. -/
def coyonedaIso (b : B) : coyoneda.obj (op (L.obj b)) ≅ G ⋙ coyoneda.obj (op b) :=
  NatIso.ofComponents (fun c => (adj.homEquiv b c).toIso) fun g => by
    ext x
    exact adj.homEquiv_naturality_right x g

include adj in
/-- A functor with a left adjoint has a pro-left adjoint. -/
theorem hasProLeftAdjoint : G.HasProLeftAdjoint := fun b =>
  IsIndObject.map (Functor.whiskerLeft (unopUnop A) (coyonedaIso adj b).hom)
    (Pro.yoneda.obj (L.obj b)).unop.property

/-- The pro-left adjoint is the left adjoint, if there is one. -/
def proLeftAdjointIso (h : G.HasProLeftAdjoint) : G.proLeftAdjoint h ≅ L ⋙ Pro.yoneda :=
  NatIso.ofComponents (fun b => (ObjectProperty.isoMk _ (coyonedaIso adj b)).op) fun {b b'} f => by
    apply Quiver.Hom.unop_inj
    apply ObjectProperty.hom_ext
    ext c x
    exact (adj.homEquiv_naturality_left f x).symm

end ComplementaryLemmas.ProAdjoint
