/-
Torsors under an affine group in the form used for associated bundles.
-/
import Canon.ClassicalLanglands.AssociatedBundle
import Canon.ClassicalLanglands.Torsor
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Algebra
import Mathlib.AlgebraicGeometry.Group.Affine

/-!
# Torsor actions on schemes over a field

The associated bundle is built from a morphism `π : P → Y` and an action `α : P × G → P`. This
file records the laws of a torsor for these data, with the points of `G = Spec H` over an algebra
`R` written as algebra maps `H → R`, and derives them from a torsor under `Spec H`. In particular
the projection of such a torsor is affine.

## Main results

* `ClassicalLanglands.IsTorsorAction`
* `ClassicalLanglands.isTorsorAction_of_schemeTorsor`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry WithConv
open scoped MonObj

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)

/-- The point of `P × G` with the given coordinates over an algebra. -/
def productPoint {R : Type u} [CommRing R] [Algebra k R] (x : Spec (.of R) ⟶ P)
    (hx : x ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (g : WithConv (H →ₐ[k] R)) :
    Spec (.of R) ⟶ pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) :=
  pullback.lift x (Spec.map (CommRingCat.ofHom g.ofConv.toRingHom))
    (by rw [hx, ← Spec.map_comp, ← CommRingCat.ofHom_comp, AlgHom.toRingHom_eq_coe,
      AlgHom.comp_algebraMap])

@[reassoc (attr := simp)]
theorem productPoint_fst {R : Type u} [CommRing R] [Algebra k R] (x : Spec (.of R) ⟶ P)
    (hx : x ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (g : WithConv (H →ₐ[k] R)) : productPoint f π x hx g ≫ pullback.fst _ _ = x :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem productPoint_snd {R : Type u} [CommRing R] [Algebra k R] (x : Spec (.of R) ⟶ P)
    (hx : x ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (g : WithConv (H →ₐ[k] R)) :
    productPoint f π x hx g ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom g.ofConv.toRingHom) :=
  pullback.lift_snd _ _ _

/-- The laws of a torsor under `G = Spec H` for an action `α` over `π`: the unit and the
associativity on points over `k`-algebras, the cartesian square of action and projection, and
`π` affine, faithfully flat and locally of finite presentation. -/
structure IsTorsorAction (hα : α ≫ π = pullback.fst _ _ ≫ π) : Prop where
  /-- The projection is affine. -/
  isAffineHom : IsAffineHom π
  /-- The projection is flat. -/
  flat : Flat π
  /-- The projection is surjective. -/
  surjective : Surjective π
  /-- The projection is locally of finite presentation. -/
  locallyOfFinitePresentation : LocallyOfFinitePresentation π
  /-- Two points over the same point of `Y` differ by a unique point of the group. -/
  isPullback : IsPullback α (pullback.fst _ _) π π
  /-- The unit acts trivially. -/
  act_one {R : Type u} [CommRing R] [Algebra k R] (x : Spec (.of R) ⟶ P)
    (hx : x ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R))) :
    productPoint f π x hx (1 : WithConv (H →ₐ[k] R)) ≫ α = x
  /-- The action is associative. -/
  act_mul {R : Type u} [CommRing R] [Algebra k R] (x : Spec (.of R) ⟶ P)
    (hx : x ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k R)))
    (g h : WithConv (H →ₐ[k] R)) :
    productPoint f π (productPoint f π x hx g ≫ α)
        (by rw [Category.assoc, reassoc_of% hα, productPoint_fst_assoc, hx]) h ≫ α =
      productPoint f π x hx (g * h) ≫ α

end ClassicalLanglands

namespace ClassicalLanglands

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)

/-- A torsor under `Spec H` satisfies the laws of a torsor action, for its action read on
schemes over the base of `Y`. -/
theorem isTorsorAction_of_schemeTorsor
    (α : pullback (P.proj.left ≫ Y.hom) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶
      P.tot.left)
    (hact : α = (pullback.congrHom (Over.w P.proj) rfl).hom ≫ P.act.left)
    (hα : α ≫ P.proj.left = pullback.fst _ _ ≫ P.proj.left) :
    IsTorsorAction Y.hom P.proj.left α hα := by
  have : IsAffineHom ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k H))))
  let e := pullback.congrHom (Over.w P.proj) (rfl : Spec.map (CommRingCat.ofHom (algebraMap k H)) = _)
  -- a point of `P` and one of the group, as morphisms over `Spec k`
  let pt {R : Type u} [CommRing R] [Algebra k R] (x : Spec (.of R) ⟶ P.tot.left)
      (hx : x ≫ P.proj.left ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap k R))) :
      (Spec (CommRingCat.of R)).asOver (Spec (CommRingCat.of k)) ⟶ P.tot :=
    Over.homMk x (by rw [← Over.w P.proj]; exact hx)
  have key {R : Type u} [CommRing R] [Algebra k R] (x : Spec (.of R) ⟶ P.tot.left)
      (hx : x ≫ P.proj.left ≫ Y.hom = Spec.map (CommRingCat.ofHom (algebraMap k R)))
      (g : WithConv (H →ₐ[k] R)) :
      productPoint Y.hom P.proj.left x hx g ≫ α =
        (lift (pt x hx) (Spec.mapMulEquiv g) ≫ P.act).left := by
    subst hact
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P.act.left) ?_)
    refine Eq.trans ?_ (Over.lift_left (pt x hx) (Spec.mapMulEquiv g)).symm
    apply pullback.hom_ext
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
      exact (Category.comp_id x).trans (pullback.lift_fst _ _ _).symm
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      refine (pullback.lift_snd_assoc _ _ _ _).trans ?_
      exact (Category.comp_id _).trans (pullback.lift_snd _ _ _).symm
  refine ⟨P.isAffineHom_proj, P.flat, P.surjective, P.locallyOfFinitePresentation, ?_, fun x hx ↦ ?_, fun x hx g h ↦ ?_⟩
  · refine (P.isPullback.map (Over.forget _)).of_iso e.symm (Iso.refl _) (Iso.refl _)
      (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · exact (Category.comp_id _).trans
        (((congrArg (e.inv ≫ ·) hact).trans (Iso.inv_hom_id_assoc e _)).symm)
    · exact (Category.comp_id _).trans ((Iso.inv_comp_eq e).2
        ((pullback.lift_fst _ _ _).trans (Category.comp_id _)).symm).symm
  · refine (key x hx 1).trans ?_
    rw [map_one]
    exact congrArg (fun φ : _ ⟶ P.tot => φ.left) (P.action.act_one_point (pt x hx))
  · refine (key _ _ h).trans (Eq.trans ?_ (key x hx (g * h)).symm)
    rw [map_mul]
    refine (congrArg (fun φ : _ ⟶ P.tot => φ.left) ?_).trans
      (congrArg (fun φ : _ ⟶ P.tot => φ.left) (P.action.act_mul (pt x hx)
        (Spec.mapMulEquiv g) (Spec.mapMulEquiv h)).symm)
    refine congrArg (· ≫ P.act) (congrArg (lift · _) (Over.OverMorphism.ext ?_))
    exact key x hx g

end ClassicalLanglands
