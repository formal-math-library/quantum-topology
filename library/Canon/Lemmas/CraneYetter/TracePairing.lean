/-
The trace pairing of a ribbon fusion category is perfect.
-/
import Canon.Lemmas.CraneYetter.TraceDual
import Canon.Lemmas.TensorCat.SplitSimple
import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# The trace pairing of a ribbon fusion category is perfect

In a braided category with duals and an automorphism `θ` of the identity functor, the spaces
of morphisms `X ⟶ Y` and `Y ⟶ X` are paired by `(f, g) ↦ tr (f ≫ g)`, the trace being that
of `θ`.

* `CraneYetter.eq_zero_of_forall_trace_comp_eq_zero`: when `X` and `Y` are finite direct sums
  of members of a family of objects with scalar endomorphisms and non-zero dimensions,
  without morphisms between distinct members, only the zero morphism `Y ⟶ X` pairs to zero
  with all morphisms `X ⟶ Y`.
* `CraneYetter.ribbonScalarDim_ne_zero_of_decomposition`: an object with scalar endomorphisms
  has a non-zero dimension, when its product with its dual is a finite direct sum of members
  of such a family that contains the unit object.
* `CraneYetter.existsUnique_trace_comp_eq`: in a ribbon fusion category whose simple objects
  have the scalars as endomorphisms, every vector of a basis of the morphisms `X ⟶ Y` has
  exactly one dual vector among the morphisms `Y ⟶ X`.
-/

open CategoryTheory MonoidalCategory TensorCat CategoryTheory.Semisimple

universe w v u

namespace CraneYetter

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

section Family

variable [MonoidalPreadditive C] [MonoidalLinear k C]
  (hunit : Function.Bijective (algebraMap k (End (𝟙_ C)))) (θ : 𝟭 C ≅ 𝟭 C)
  {I : Type*} {S : I → C}

include hunit

/-- A morphism between two members of a family of objects with scalar endomorphisms and
non-zero dimensions, without morphisms between distinct members, is zero when its composites
with all morphisms in the opposite direction have the trace zero. -/
theorem eq_zero_of_forall_trace_comp_eq_zero_of_family (o : HomOrthogonal S)
    (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    (hd : ∀ i, ribbonScalarDim k θ (S i) ≠ 0) {a a' : I} (w : S a' ⟶ S a)
    (hw : ∀ u : S a ⟶ S a', endScalar k (ribbonTrace θ (u ≫ w)) = 0) : w = 0 := by
  by_cases h : a' = a
  · subst h
    obtain ⟨c, rfl⟩ := hs a' w
    have h1 := hw (𝟙 _)
    rw [Category.id_comp, endScalar_ribbonTrace_smul hunit] at h1
    rw [(mul_eq_zero.1 h1).resolve_right (hd a'), zero_smul]
  · exact o.eq_zero h w

/-- The trace pairing is non-degenerate. Let `X` and `Y` be finite direct sums of members of
a family of objects with scalar endomorphisms and non-zero dimensions, without morphisms
between distinct members. A morphism `g : Y ⟶ X` with `tr (f ≫ g) = 0` for all
`f : X ⟶ Y` is zero. -/
theorem eq_zero_of_forall_trace_comp_eq_zero (o : HomOrthogonal S)
    (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    (hd : ∀ i, ribbonScalarDim k θ (S i) ≠ 0) {X Y : C} (DX : Decomposition S X)
    (DY : Decomposition S Y) (g : Y ⟶ X)
    (hg : ∀ f : X ⟶ Y, endScalar k (ribbonTrace θ (f ≫ g)) = 0) : g = 0 := by
  rw [← DX.comp_total g]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : g ≫ DX.π j = 0 := by
    rw [← DY.total_comp (g ≫ DX.π j)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hw : DY.ι i ≫ g ≫ DX.π j = 0 :=
      eq_zero_of_forall_trace_comp_eq_zero_of_family hunit θ o hs hd _ fun u => by
        have h1 := hg (DX.π j ≫ u ≫ DY.ι i)
        rwa [Category.assoc, Category.assoc, ribbonTrace_comm, Category.assoc,
          Category.assoc] at h1
    rw [hw, Limits.comp_zero]
  rw [hj, Limits.zero_comp]

/-- The dimension of an object `X` with scalar endomorphisms is not zero, when `X ⊗ Xᘁ` is a
finite direct sum of members of a family of objects with scalar endomorphisms, without
morphisms between distinct members, one of which is isomorphic to the unit object: the unit
object occurs once in `X ⊗ Xᘁ`. -/
theorem ribbonScalarDim_ne_zero_of_decomposition (o : HomOrthogonal S)
    (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i)) (h0 : ∀ i, 𝟙 (S i) ≠ 0)
    {u : I} (eu : S u ≅ 𝟙_ C) (X : C) (hX : ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X)
    (hX0 : 𝟙 X ≠ 0) (D : Decomposition S (X ⊗ (Xᘁ : C))) : ribbonScalarDim k θ X ≠ 0 := by
  intro h
  have h1 : ribbonDim θ X = 0 := (endScalar_eq_zero_iff hunit _).mp h
  rw [ribbonDim, ribbonTrace_eq_braiding_comp_evaluation] at h1
  refine coevaluation_comp_ne_zero_of_decomposition o hs h0 eu X (Xᘁ : C) hX hX0 D ?_ h1
  intro h2
  have h3 : ((𝟙 X ≫ θ.hom.app X) ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom) ≫ ε_ X (Xᘁ : C) =
      ((𝟙 X ≫ θ.hom.app X) ▷ (Xᘁ : C) ≫ (β_ X (Xᘁ : C)).hom) ≫ 0 := by
    rw [Category.assoc, h2, Limits.comp_zero]
  exact evaluation_ne_zero X (Xᘁ : C) hX0 ((cancel_epi _).mp h3)

end Family

/-- The trace pairing of a ribbon fusion category is perfect. Let the simple objects of a
ribbon fusion category have the scalars as endomorphisms, and let `b` be a basis of the
morphisms `X ⟶ Y`. For every index `i` exactly one morphism `g : Y ⟶ X` is dual to `b i`:
`tr (b i ≫ g) = 1` and `tr (b j ≫ g) = 0` for the other indices `j`. -/
theorem existsUnique_trace_comp_eq {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsPremodular k θ)
    (hend : ∀ (X : C) [Simple X], Module.finrank k (X ⟶ X) = 1) {X Y : C} {ι : Type*}
    (b : Module.Basis ι k (X ⟶ Y)) (i : ι) [dec : ∀ j, Decidable (j = i)] :
    ∃! g : Y ⟶ X, ∀ j, endScalar k (ribbonTrace θ (b j ≫ g)) = if j = i then 1 else 0 := by
  have hF : IsFusion k C := hθ.1
  have := hF.monoidalPreadditiveB
  have := hF.monoidalLinear
  have hunit := hF.unit_end
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := hF.finite_hom
  have := IsLocallyFinite.hasKernels k C
  let S : SimpleClass C → C := fun a => a.out
  have o : HomOrthogonal S := SimpleClass.homOrthogonal_out
  have hbij : ∀ a, Function.Bijective (algebraMap k (End (S a))) := fun a =>
    (bijective_algebraMap_end_iff_finrank _).2 (hend a.out)
  have hs : ∀ a (f : S a ⟶ S a), ∃ c : k, f = c • 𝟙 (S a) := fun a f => by
    obtain ⟨c, hc⟩ := exists_smul_id_eq (hbij a) f
    exact ⟨c, hc.symm⟩
  have h0 : ∀ a, 𝟙 (S a) ≠ 0 := fun a => id_ne_zero_of_bijective_algebraMap (hbij a)
  obtain ⟨eu⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  have hdec : ∀ Z : C, Nonempty (Decomposition S Z) := nonempty_decomposition_out k
  have hd : ∀ a, ribbonScalarDim k θ (S a) ≠ 0 := fun a => by
    obtain ⟨D⟩ := hdec (S a ⊗ ((S a)ᘁ : C))
    exact ribbonScalarDim_ne_zero_of_decomposition hunit θ o hs h0 eu (S a) (hs a) (h0 a) D
  have hnd : ∀ {X Y : C} (g : Y ⟶ X),
      (∀ f : X ⟶ Y, endScalar k (ribbonTrace θ (f ≫ g)) = 0) → g = 0 := fun {X Y} g hg => by
    obtain ⟨DX⟩ := hdec X
    obtain ⟨DY⟩ := hdec Y
    exact eq_zero_of_forall_trace_comp_eq_zero hunit θ o hs hd DX DY g hg
  let p : (X ⟶ Y) →ₗ[k] (Y ⟶ X) →ₗ[k] k :=
    LinearMap.mk₂ k (fun f g => endScalar k (ribbonTrace θ (f ≫ g)))
      (fun f f' g => by rw [Preadditive.add_comp, endScalar_ribbonTrace_add hunit])
      (fun c f g => by rw [Linear.smul_comp, endScalar_ribbonTrace_smul hunit]; rfl)
      (fun f g g' => by rw [Preadditive.comp_add, endScalar_ribbonTrace_add hunit])
      (fun c f g => by rw [Linear.comp_smul, endScalar_ribbonTrace_smul hunit]; rfl)
  have hp : Function.Injective p := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    refine hnd f fun g => ?_
    rw [ribbonTrace_comm]
    exact congrArg (fun φ : (Y ⟶ X) →ₗ[k] k => φ g) hf
  have hp' : Function.Injective p.flip := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    exact hnd g fun f => congrArg (fun φ : (X ⟶ Y) →ₗ[k] k => φ f) hg
  have hperf : p.IsPerfPair := LinearMap.IsPerfPair.of_injective hp hp'
  have hcoord : ∀ g : Y ⟶ X, p.flip g = b.coord i ↔
      ∀ j, endScalar k (ribbonTrace θ (b j ≫ g)) = if j = i then 1 else 0 := fun g => by
    constructor
    · intro h j
      have h1 := congrArg (fun φ : (X ⟶ Y) →ₗ[k] k => φ (b j)) h
      refine h1.trans ?_
      change b.repr (b j) i = _
      rw [b.repr_self, Finsupp.single_apply]
    · intro h
      refine b.ext fun j => (h j).trans ?_
      change _ = b.repr (b j) i
      rw [b.repr_self, Finsupp.single_apply]
  obtain ⟨g, hg⟩ := (LinearMap.IsPerfPair.bijective_right p).2 (b.coord i)
  exact ⟨g, (hcoord g).1 hg, fun g' hg' =>
    (LinearMap.IsPerfPair.bijective_right p).1 (((hcoord g').2 hg').trans hg.symm)⟩

end CraneYetter
