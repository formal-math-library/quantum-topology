import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.AnimatedLocality
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Trivialised
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# Cosets of a closed subgroup

A surjection `π` of Hopf algebras from `H'` to `H` makes `G = Spec H` a closed subgroup of
`G' = Spec H'`.  The group `G'` acts on its cosets, and `pt/G` is the quotient prestack of the
cosets by `G'`, compatibly with the maps to `pt/G'`.  When `Spec B` receives `G'` with the cosets
as fibres and etale locally every point, the cosets map to the points of `Spec B` by a fully
faithful etale local surjection.

## Main definitions and results

* `DerivedGeometry.cosetAction`: the cosets, acted on by `G'`.
* `DerivedGeometry.toCosets`: the map from `pt/G`, with `DerivedGeometry.toCosets_torsorFunctor`.
* `DerivedGeometry.isUniversalMapTo_toCosets_comp`: it keeps universal maps to derived stacks.
* `DerivedGeometry.cosetsToBase`: the map to the points of `Spec B`.
* `DerivedGeometry.isUniversalMapTo_cosetsToBase_comp`: it keeps universal maps to derived stacks.
-/

universe u

open CategoryTheory Opposite HopfAlgebra Simplicial SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] (π : H' →ₐc[k] H)

/-- Precomposition with a homomorphism commutes with change of algebra. -/
theorem pointsMap_pointsPrecomp {R S : CommAlgCat.{u} k} (f : R ⟶ S) (s : Points k H R) :
    HopfAlgebra.pointsMap k H' f.hom (pointsPrecomp π R s) = pointsPrecomp π S (HopfAlgebra.pointsMap k H f.hom s) :=
  Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))

/-- A surjection of Hopf algebras is injective on points. -/
theorem pointsPrecomp_injective (hπ : Function.Surjective π) (R : CommAlgCat.{u} k) :
    Function.Injective (pointsPrecomp π R) := fun s t h => by
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
  obtain ⟨y, rfl⟩ := hπ x
  exact DFunLike.congr_fun
    (congrArg (fun g : Points k H' R => (g : WithConv (H' →ₐ[k] R)).ofConv) h) y

/-- The points of a closed subgroup in those of the group. -/
abbrev subgroupPoints (R : CommAlgCat.{u} k) : Subgroup (Points k H' R) :=
  (pointsPrecomp π R).range

/-- The cosets of a closed subgroup over an algebra. -/
abbrev Cosets (R : CommAlgCat.{u} k) : Type u := Points k H' R ⧸ subgroupPoints π R

/-- Change of algebra on cosets. -/
def cosetMap {R S : CommAlgCat.{u} k} (f : R ⟶ S) : Cosets π R → Cosets π S :=
  Quotient.map' (HopfAlgebra.pointsMap k H' f.hom) fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    obtain ⟨s, hs⟩ := h
    refine ⟨HopfAlgebra.pointsMap k H f.hom s, ?_⟩
    rw [← pointsMap_pointsPrecomp, hs, map_mul, map_inv]

/-- The coset of a point goes to that of its image. -/
theorem cosetMap_mk {R S : CommAlgCat.{u} k} (f : R ⟶ S) (g : Points k H' R) :
    cosetMap π f (QuotientGroup.mk g) = QuotientGroup.mk (HopfAlgebra.pointsMap k H' f.hom g) :=
  rfl

/-- The functor of cosets. -/
def cosetFunctor : CommAlgCat.{u} k ⥤ Type u where
  obj R := Cosets π R
  map f := TypeCat.ofHom (cosetMap π f)
  map_id R := by
    ext x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact (cosetMap_mk π (𝟙 R) g).trans (congrArg QuotientGroup.mk (Units.ext rfl))
  map_comp {R S T} f g := by
    ext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    exact (cosetMap_mk π (f ≫ g) a).trans (congrArg QuotientGroup.mk (Units.ext rfl))

/-- Translation of cosets. -/
def cosetTranslation (R : CommAlgCat.{u} k) : Points k H' R →* Function.End (Cosets π R) where
  toFun g x := g • x
  map_one' := funext (one_smul _)
  map_mul' g h := funext (mul_smul g h)

/-- Translation of cosets commutes with change of algebra. -/
theorem cosetMap_smul {R S : CommAlgCat.{u} k} (f : R ⟶ S) (g : Points k H' R) (x : Cosets π R) :
    cosetMap π f (g • x) = HopfAlgebra.pointsMap k H' f.hom g • cosetMap π f x := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  rw [MulAction.Quotient.smul_mk, cosetMap_mk, cosetMap_mk, MulAction.Quotient.smul_mk,
    smul_eq_mul, smul_eq_mul, map_mul]

/-- The cosets of a closed subgroup, acted on by the group. -/
def cosetAction : ActedFunctor (affineGroupFunctor k H') where
  space := cosetFunctor π
  act := cosetTranslation π
  natural f g x := cosetMap_smul π f g x

/-- The subgroup is the stabiliser of the coset of the unit. -/
theorem cosetTranslation_unit_iff {R S : CommAlgCat.{u} k} (f : R ⟶ S) (g : Points k H' S) :
    cosetTranslation π S g (cosetMap π f (QuotientGroup.mk 1)) = QuotientGroup.mk 1 ↔
      g ∈ subgroupPoints π S := by
  rw [cosetMap_mk, map_one]
  refine QuotientGroup.eq.trans ?_
  change (g * 1)⁻¹ * 1 ∈ subgroupPoints π S ↔ _
  rw [mul_one, mul_one, Subgroup.inv_mem_iff]

/-- The trivial torsor of `G` as the coset of the unit. -/
def toCosets :
    (ClassicalPrestack.classifying (affineGroupFunctor k H)).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.quotient (cosetAction π)).toBasedCategory where
  obj a := ⟨a.base, QuotientGroup.mk (1 : Points k H' a.base)⟩
  map {_ b} f := ⟨f.base, pointsPrecomp π b.base f.elem, (cosetTranslation_unit_iff π f.base _).2 ⟨f.elem, rfl⟩⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext rfl (map_one (pointsPrecomp π a.base))
  map_comp {_ _ c} f g := ActedFunctor.QuotientPoint.Hom.ext rfl
    ((map_mul (pointsPrecomp π c.base) g.elem _).trans
      (congrArg (pointsPrecomp π c.base g.elem * ·) (pointsMap_pointsPrecomp π g.base f.elem).symm))
  w := rfl

/-- Over `pt/G'` it is the map of classifying prestacks of the inclusion. -/
theorem toCosets_torsorFunctor :
    (toCosets π).toFunctor ⋙ (cosetAction π).torsorFunctor = (classifyingFunctor π).toFunctor :=
  rfl

/-- The map from `pt/G` is faithful. -/
theorem faithful_toCosets (hπ : Function.Surjective π) : (toCosets π).toFunctor.Faithful :=
  ⟨fun {_ b} _ _ h => ActedFunctor.QuotientPoint.Hom.ext
    (congrArg ActedFunctor.QuotientPoint.Hom.base h :)
    (pointsPrecomp_injective π hπ b.base (congrArg ActedFunctor.QuotientPoint.Hom.elem h :))⟩

/-- The map from `pt/G` is full. -/
theorem full_toCosets : (toCosets π).toFunctor.Full :=
  ⟨fun {a b} f => by
    obtain ⟨s, hs⟩ := (cosetTranslation_unit_iff π f.base f.elem).1 f.act_map
    exact ⟨⟨f.base, s, rfl⟩, ActedFunctor.QuotientPoint.Hom.ext rfl hs⟩⟩

/-- **The classifying prestack of a closed subgroup is the quotient of its cosets**: universal maps
to derived stacks of one give those of the other. -/
theorem isUniversalMapTo_toCosets_comp (hπ : Function.Surjective π)
    (hconerve : ∀ F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, IsEtaleConerve F →
      ∃ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
        animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge ∧
          IsAugmentedCechConerve f (conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k))
    {Z : Over (animatedAlgebras k)}
    {η : (ClassicalPrestack.quotient (cosetAction π)).animatedPoints ⟶ Z}
    (hη : IsUniversalMapTo IsDerivedStack η) :
    IsUniversalMapTo IsDerivedStack (ClassicalPrestack.animatedPointsMap (toCosets π) ≫ η) := by
  have := faithful_toCosets π hπ
  have := full_toCosets π
  refine ClassicalPrestack.isUniversalMapTo_animatedPointsMap_comp hconerve _ (fun y => ?_) hη
  obtain ⟨R, x⟩ := y
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  refine ⟨⟨R, PUnit.unit⟩, ⟨𝟙 R, (g⁻¹ : Points k H' R), ?_⟩, RingHom.Etale.of_bijective Function.bijective_id,
    RingHom.FaithfullyFlat.of_bijective Function.bijective_id⟩
  change QuotientGroup.mk (g⁻¹ * HopfAlgebra.pointsMap k H' (𝟙 R : R ⟶ R).hom g) =
    QuotientGroup.mk (1 : Points k H' R)
  exact congrArg QuotientGroup.mk
    ((congrArg (g⁻¹ * ·) (Units.ext rfl)).trans (inv_mul_cancel g))

variable {B : CommAlgCat.{u} k} (ι : B →ₐ[k] H')
  (hfib : ∀ (R : CommAlgCat.{u} k) (g₁ g₂ : Points k H' R),
    (g₁ : WithConv (H' →ₐ[k] R)).ofConv.comp ι = (g₂ : WithConv (H' →ₐ[k] R)).ofConv.comp ι ↔
      g₁⁻¹ * g₂ ∈ subgroupPoints π R)

/-- The point of `Spec B` under a coset. -/
def cosetBase (R : CommAlgCat.{u} k) : Points k H' R ⧸ subgroupPoints π R → (B ⟶ R) :=
  Quotient.lift (fun g : Points k H' R =>
      CommAlgCat.ofHom ((g : WithConv (H' →ₐ[k] R)).ofConv.comp ι)) fun g₁ g₂ h =>
    CommAlgCat.hom_ext ((hfib R g₁ g₂).2 (QuotientGroup.leftRel_apply.1 h))

/-- Cosets over one point of the base are equal. -/
theorem cosetBase_injective (R : CommAlgCat.{u} k) : Function.Injective (cosetBase π ι hfib R) :=
  fun x y h => by
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
    exact QuotientGroup.eq.2 ((hfib R g₁ g₂).1 (congrArg CommAlgCat.Hom.hom h))

/-- The cosets map to the points of the base. -/
def cosetsToBase :
    (ClassicalPrestack.ofFunctor (cosetAction π).space).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.ofFunctor (coyoneda.obj (op B))).toBasedCategory :=
  ClassicalPrestack.ofFunctorMap
    { app := fun R => TypeCat.ofHom (cosetBase π ι hfib R)
      naturality := fun R S f => by
        ext x
        obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
        rfl }

/-- **Universal maps of the base to derived stacks restrict to universal maps of the cosets**, when
points of the base lift to the group after etale coverings. -/
theorem isUniversalMapTo_cosetsToBase_comp
    (hcover : ∀ (R : CommAlgCat.{u} k) (y : B ⟶ R), ∃ (S : CommAlgCat.{u} k) (f : R ⟶ S)
      (g : Points k H' S), f.hom.toRingHom.Etale ∧ f.hom.toRingHom.FaithfullyFlat ∧
        (g : WithConv (H' →ₐ[k] S)).ofConv.comp ι = (y ≫ f).hom)
    (hconerve : ∀ F : AugmentedSimplexCategory ⥤ CommAlgCat.{u} k, IsEtaleConerve F →
      ∃ (A B : (animatedAlgebras k) _⦋0⦌) (f : SSet.Edge A B),
        animatedAlgebras.IsEtale f.edge ∧ animatedAlgebras.IsFaithfullyFlat f.edge ∧
          IsAugmentedCechConerve f (conerveDiagram F ≫ animatedAlgebras.ofAlgebraFunctor k))
    {Z : Over (animatedAlgebras k)}
    {η : (ClassicalPrestack.ofFunctor (coyoneda.obj (op B))).animatedPoints ⟶ Z}
    (hη : IsUniversalMapTo IsDerivedStack η) :
    IsUniversalMapTo IsDerivedStack
      (ClassicalPrestack.animatedPointsMap (cosetsToBase π ι hfib) ≫ η) := by
  have : (cosetsToBase π ι hfib).toFunctor.Faithful :=
    ⟨fun {_ _} _ _ h => CategoryOfElements.ext _ _ _ (congrArg Subtype.val h :)⟩
  have : (cosetsToBase π ι hfib).toFunctor.Full :=
    ⟨fun {a b} f => by
      refine ⟨CategoryOfElements.homMk a b f.1 (cosetBase_injective π ι hfib b.1 ?_),
        CategoryOfElements.ext _ _ _ rfl⟩
      obtain ⟨R, x⟩ := a
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      exact f.2⟩
  refine ClassicalPrestack.isUniversalMapTo_animatedPointsMap_comp hconerve _ (fun y => ?_) hη
  obtain ⟨R, y⟩ := y
  obtain ⟨S, f, g, h₁, h₂, hg⟩ := hcover R y
  exact ⟨⟨S, QuotientGroup.mk g⟩, CategoryOfElements.homMk _ _ f
    (CommAlgCat.hom_ext hg.symm), h₁, h₂⟩

end DerivedGeometry
