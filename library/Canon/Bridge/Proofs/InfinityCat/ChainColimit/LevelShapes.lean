import Canon.Bridge.Proofs.InfinityCat.ChainColimit.Chains
import Canon.Bridge.Proofs.InfinityCat.GroupoidBase
import Mathlib.CategoryTheory.Core
import Mathlib.CategoryTheory.NatIso

/-!
# Chains of a relative category over their shapes

A functor that inverts a class of arrows sends the chains of one length, with transformations in
the class, to the groupoid of chains of its target.  When isomorphisms of the target lift to
isomorphisms in the class so do isomorphisms of chains, and then a map of relative categories over
the target gives a weak equivalence of nerves of chains as soon as it gives one on every fibre.

## Main definitions

* `Canon.ChainLevel.shape`: the functor to the shapes.
* `Canon.ChainLevel.LiftsIsosIn`: isomorphisms lift into the class.
* `Canon.ChainLevel.fibreMap`: the functor between the fibres over a shape.

## Main results

* `Canon.ChainLevel.liftsIsos_shape`
* `Canon.ChainLevel.isWeakEquivalence_map_of_fibres`
-/

open CategoryTheory Simplicial Opposite

noncomputable section

namespace Canon.ChainLevel

variable {K K' E : Type} [SmallCategory K] [SmallCategory K'] [Category.{0} E]
  {W : MorphismProperty K} [W.IsMultiplicative]

/-- The chain of images in the target, in the groupoid of such chains. -/
def shape (idx : K ⥤ E) (hW : ∀ ⦃a b : K⦄ (f : a ⟶ b), W f → IsIso (idx.map f)) (k : ℕ) :
    ChainLevel W k ⥤ Core (ComposableArrows E k) where
  obj c := ⟨c.obj ⋙ idx⟩
  map {c d} f :=
    haveI : ∀ i, IsIso ((Functor.whiskerRight f.hom idx).app i) := fun i => hW _ (f.property i)
    haveI := NatIso.isIso_of_isIso_app (Functor.whiskerRight f.hom idx)
    ⟨asIso (Functor.whiskerRight f.hom idx)⟩
  map_id c := Core.hom_ext (by ext i; exact idx.map_id _)
  map_comp f g := Core.hom_ext (by ext i; exact idx.map_comp _ _)

variable (W) in
/-- Isomorphisms out of images lift to isomorphisms in the class. -/
def LiftsIsosIn (idx : K ⥤ E) : Prop :=
  ∀ (a : K) (X : E) (e : idx.obj a ≅ X), ∃ (b : K) (i : a ≅ b) (h : idx.obj b = X),
    W i.hom ∧ W i.inv ∧ idx.map i.hom ≫ eqToHom h = e.hom

theorem eqToHom_core {C : Type*} [Category* C] {X Y : Core C} (h : X = Y) :
    (eqToHom h).iso.hom = eqToHom (congrArg Core.of h) := by
  subst h
  rfl

theorem conj_eqToHom {A B G G' P Q : E} {x : A ⟶ B} {ea : A ⟶ G} {eb : B ⟶ G'} {f : G ⟶ G'}
    (w : x ≫ eb = ea ≫ f) (p : P = G) (q : Q = G') :
    x ≫ eb ≫ eqToHom q.symm = (ea ≫ eqToHom p.symm) ≫ eqToHom p ≫ f ≫ eqToHom q.symm := by
  subst p q
  simp [w]

variable {idx : K ⥤ E} (hW : ∀ ⦃a b : K⦄ (f : a ⟶ b), W f → IsIso (idx.map f))

/-- If isomorphisms lift into the class, isomorphisms of shapes lift to chains. -/
theorem liftsIsos_shape (hl : LiftsIsosIn W idx) (k : ℕ) : (shape idx hW k).LiftsIsos := by
  intro c g e
  obtain ⟨g⟩ := g
  let e' : c.obj ⋙ idx ≅ g := e.hom.iso
  choose b i h hi hi' he using fun r => hl (c.obj.obj r) (g.obj r) (e'.app r)
  let y : ChainLevel W k := ⟨c.obj.copyObj b i⟩
  let u : c ≅ y :=
    { hom := ⟨(c.obj.isoCopyObj b i).hom, hi⟩
      inv := ⟨(c.obj.isoCopyObj b i).inv, hi'⟩
      hom_inv_id := WideSubcategory.hom_ext _ (c.obj.isoCopyObj b i).hom_inv_id
      inv_hom_id := WideSubcategory.hom_ext _ (c.obj.isoCopyObj b i).inv_hom_id }
  have hr : ∀ r, idx.map (i r).hom = e'.hom.app r ≫ eqToHom (h r).symm := fun r => by
    rw [← cancel_mono (eqToHom (h r)), he r, Category.assoc, eqToHom_trans, eqToHom_refl,
      Category.comp_id]
    rfl
  have hy : (shape idx hW k).obj y = ⟨g⟩ := by
    refine congrArg Core.mk (CategoryTheory.Functor.ext h fun r r' f => ?_)
    show idx.map ((i r).inv ≫ c.obj.map f ≫ (i r').hom) = _
    refine (cancel_epi (idx.map (i r).hom)).1 ?_
    rw [← idx.map_comp, Iso.hom_inv_id_assoc, idx.map_comp, hr r', hr r]
    exact conj_eqToHom (e'.hom.naturality f) (h r) (h r')
  refine ⟨y, u, hy, Core.hom_ext (NatTrans.ext (funext fun r => ?_))⟩
  show idx.map (i r).hom ≫ (eqToHom hy).iso.hom.app r = e'.hom.app r
  rw [eqToHom_core, eqToHom_app]
  exact he r

variable {W' : MorphismProperty K'} [W'.IsMultiplicative] (j : K ⥤ K')
  (hj : ∀ ⦃a b : K⦄ (f : a ⟶ b), W f → W' (j.map f))
  {idx' : K' ⥤ E} (hW' : ∀ ⦃a b : K'⦄ (f : a ⟶ b), W' f → IsIso (idx'.map f))

/-- Carrying chains keeps their shapes. -/
theorem map_shape (k : ℕ) :
    ChainLevel.map j hj k ⋙ shape idx' hW' k = shape (j ⋙ idx') (fun _ _ f hf => hW' (j.map f) (hj f hf)) k :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => heq_of_eq (Core.hom_ext rfl)

/-- The functor between the fibres over a shape. -/
def fibreMap (k : ℕ) (g : Core (ComposableArrows E k)) :
    (ChainLevel.map j hj k ⋙ shape idx' hW' k).Fiber g ⥤ (shape idx' hW' k).Fiber g :=
  Functor.Fiber.inducedFunctor
    (F := Functor.Fiber.fiberInclusion ⋙ ChainLevel.map j hj k)
    (Functor.Fiber.fiberInclusion_comp_eq_const
      (p := ChainLevel.map j hj k ⋙ shape idx' hW' k) (S := g))

/-- A map of relative categories over the target gives weak equivalences of nerves of chains when
it gives them on every fibre and isomorphisms lift on both sides. -/
theorem isWeakEquivalence_map_of_fibres (hl : LiftsIsosIn W (j ⋙ idx'))
    (hl' : LiftsIsosIn W' idx') (k : ℕ)
    (h : ∀ g, IsWeakEquivalence (nerveMap (fibreMap j hj hW' k g))) :
    IsWeakEquivalence (nerveMap (ChainLevel.map j hj k)) := by
  let f := nerveMap (ChainLevel.map j hj k)
  let π' := shape idx' hW' k
  have w : f ≫ nerveMap π' = nerveMap (ChainLevel.map j hj k ⋙ π') := rfl
  refine IsWeakEquivalence.of_overLast f (nerveMap π') (fun t => ?_) (fun t => ?_) fun v => ?_
  · rw [w]
    refine CategoryTheory.Functor.LiftsIsos.isWeakEquivalence_overLast ?_ t
    rw [map_shape j hj hW']
    exact liftsIsos_shape _ hl k
  · exact (liftsIsos_shape hW' hl' k).isWeakEquivalence_overLast t
  · obtain ⟨g, rfl⟩ := ComposableArrows.mk₀_surjective v
    refine (IsWeakEquivalence.of_isIso (SSet.fibreNerve w g)).comp_iff_right.1 ?_
    have key : SSet.fibreNerve w g ≫ SSet.overSimplexMap f (nerveMap π') (SSet.groupoidNerveVertex g) =
        nerveMap (fibreMap j hj hW' k g) ≫ SSet.fibreNerve (π := π') rfl g := rfl
    rw [key]
    exact (h g).comp (IsWeakEquivalence.of_isIso _)

end Canon.ChainLevel
