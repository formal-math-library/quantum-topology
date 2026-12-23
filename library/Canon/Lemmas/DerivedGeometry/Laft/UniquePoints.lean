import Canon.AlgebraicTopology.HomotopyColimit.Basic
import Canon.DerivedGeometry.AffineMorphism
import Canon.Lemmas.DerivedGeometry.Laft.CocycleHomotopy
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart

/-!
# A cocone over which every algebra has one point

A strictly discrete left fibration with exactly one point over each vertex of a cocone restricts
to the cocone as an isomorphism.  So its points over the diagram include in those over the cocone
by a weak equivalence, as the start of a cylinder does.

## Main results

* `SSet.isWeakEquivalence_ι₀`: the start of a cylinder.
* `InfinityCat.IsDiscreteLeftFibration.isWeakEquivalence_start`: the inclusion of points.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet

noncomputable section

namespace SSet

variable {K X Y : SSet.{u}}

/-- Homotopic maps stay homotopic after composing with a map into their source. -/
theorem eqvGen_homotopy_whisker_left (a : X ⟶ Y) {f g : Y ⟶ K}
    (h : Relation.EqvGen (fun f g : Y ⟶ K => Nonempty (SSet.Homotopy f g)) f g) :
    Relation.EqvGen (fun f g : X ⟶ K => Nonempty (SSet.Homotopy f g)) (a ≫ f) (a ≫ g) := by
  induction h with
  | rel f g H =>
    obtain ⟨H⟩ := H
    exact .rel _ _ ⟨{
      h := a ▷ Δ[1] ≫ H.h
      h₀ := by rw [← Category.assoc, SSet.ι₀_comp, Category.assoc]; exact congrArg (a ≫ ·) H.h₀
      h₁ := by rw [← Category.assoc, SSet.ι₁_comp, Category.assoc]; exact congrArg (a ≫ ·) H.h₁
      rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim }⟩
  | refl f => exact .refl _
  | symm f g _ ih => exact .symm _ _ ih
  | trans f g l _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- The start of a cylinder is a weak homotopy equivalence. -/
theorem isWeakEquivalence_ι₀ : IsWeakEquivalence (ι₀ : X ⟶ X ⊗ Δ[1]) := by
  intro Z _
  have hι : (ι₀ : X ⟶ X ⊗ Δ[1]) ≫ fst _ _ = 𝟙 X := lift_fst _ _
  refine ⟨fun g => ⟨fst _ _ ≫ g, by rw [← Category.assoc, hι, Category.id_comp]; exact .refl _⟩,
    fun h h' e => ?_⟩
  have contract : ∀ h : X ⊗ (Δ[1] : SSet.{u}) ⟶ Z,
      Relation.EqvGen (fun f g : X ⊗ (Δ[1] : SSet.{u}) ⟶ Z => Nonempty (SSet.Homotopy f g))
        (fst _ _ ≫ ι₀ ≫ h) h := fun h => .rel _ _ ⟨{
    h := (α_ X (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
      X ◁ DerivedGeometry.CocycleAlgebra.simplexContraction 1 ≫ h
    h₀ := by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
      exact congrArg (h.app d) (Prod.ext rfl (stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))))
    h₁ := by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
      exact congrArg (h.app d) (Prod.ext rfl (stdSimplex.objEquiv.injective
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl)))))
    rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim }⟩
  exact .trans _ _ _ (.symm _ _ (contract h))
    (.trans _ _ _ (eqvGen_homotopy_whisker_left (fst _ _) e) (contract h'))

/-- An isomorphism before and after a weak homotopy equivalence gives one. -/
theorem IsWeakEquivalence.iso_comp_comp {X' Y' : SSet.{u}} {f : X ⟶ Y} (hf : IsWeakEquivalence f)
    (a : X' ≅ X) (b : Y ≅ Y') : IsWeakEquivalence (a.hom ≫ f ≫ b.hom) := by
  intro Z _
  refine ⟨fun g => ?_, fun h h' e => ?_⟩
  · obtain ⟨h, hh⟩ := (hf Z).1 (a.inv ≫ g)
    refine ⟨b.inv ≫ h, ?_⟩
    simpa using eqvGen_homotopy_whisker_left a.hom hh
  · have e' := (hf Z).2 (b.hom ≫ h) (b.hom ≫ h')
      (by simpa using eqvGen_homotopy_whisker_left a.inv e)
    simpa using eqvGen_homotopy_whisker_left b.inv e'

end SSet

namespace InfinityCat.IsDiscreteLeftFibration

variable {P B K T : SSet.{u}} {p : P ⟶ B} (hp : IsDiscreteLeftFibration p)

include hp

/-- With one point over each vertex of `T` the fibre product over `T` is `T`. -/
theorem isIso_snd (g : T ⟶ B) (hu : ∀ v : T _⦋0⦌, ∃! y, p.app _ y = g.app _ v) :
    IsIso ((DerivedGeometry.fibreProduct p g).ι ≫ snd P T) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  obtain ⟨n⟩ := n
  refine ⟨fun a b e => ?_, fun t => ?_⟩
  · obtain ⟨⟨a₁, a₂⟩, ha⟩ := a
    obtain ⟨⟨b₁, b₂⟩, hb⟩ := b
    obtain rfl : a₂ = b₂ := e
    refine Subtype.ext (Prod.ext (hp.simplex_ext (ha.trans hb.symm) ?_) rfl)
    obtain ⟨y, -, hy⟩ := hu (vertexOf a₂ 0)
    refine (hy _ ?_).trans (hy _ ?_).symm
    · exact ((vertexOf_app p a₁ 0).symm.trans (congrArg (vertexOf · 0) ha)).trans (vertexOf_app g a₂ 0)
    · exact ((vertexOf_app p b₁ 0).symm.trans (congrArg (vertexOf · 0) hb)).trans (vertexOf_app g a₂ 0)
  · obtain ⟨y, hy, -⟩ := hu (vertexOf t 0)
    obtain ⟨s, ⟨hs, -⟩, -⟩ := hp n.len (g.app _ t) y (hy.trans (vertexOf_app g t 0).symm)
    exact ⟨⟨(s, t), hs⟩, rfl⟩

/-- With one point over each vertex of a cocone, the points over the diagram include in those
over the cocone by a weak homotopy equivalence. -/
theorem isWeakEquivalence_start (h : K ⊗ Δ[1] ⟶ B) (hu : ∀ v : (K ⊗ (Δ[1] : SSet.{u}) : SSet.{u}) _⦋0⦌, ∃! y, p.app _ y = h.app _ v)
    (hle : Subcomplex.range ((DerivedGeometry.fibreProduct p (ι₀ ≫ h)).ι ≫ P ◁ ι₀) ≤
      DerivedGeometry.fibreProduct p h) :
    SSet.IsWeakEquivalence (Subcomplex.lift _ hle :
      (DerivedGeometry.fibreProduct p (ι₀ ≫ h) : SSet.{u}) ⟶
        DerivedGeometry.fibreProduct p h) := by
  have := hp.isIso_snd (ι₀ ≫ h) fun v => hu ((ι₀ : K ⟶ K ⊗ Δ[1]).app _ v)
  have := hp.isIso_snd h hu
  let a := asIso ((DerivedGeometry.fibreProduct p (ι₀ ≫ h)).ι ≫ snd P K)
  let b := asIso ((DerivedGeometry.fibreProduct p h).ι ≫ snd P (K ⊗ Δ[1]))
  have e : a.hom ≫ ι₀ ≫ b.inv = Subcomplex.lift _ hle := by
    rw [← Category.assoc, Iso.comp_inv_eq]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => rfl
  rw [← e]
  exact SSet.isWeakEquivalence_ι₀.iso_comp_comp a b.symm

end InfinityCat.IsDiscreteLeftFibration

end
