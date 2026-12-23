import Canon.InfinityCat.Equivalence.Sanity
import Canon.Lemmas.HigherCat.CodiscreteNerve
import Canon.Lemmas.InfinityCat.NerveProduct
import Canon.Lemmas.InfinityCat.Thickening
import Mathlib.CategoryTheory.CodiscreteCategory

/-!
# A point with many objects

The nerve of the category with objects the elements of a nonempty type `A` and exactly one
morphism between any two objects is a Kan complex equivalent to a point: its diagonal map to
each of its powers is an equivalence.  Its product with a simplicial set `S`, projected to `S`,
is a coCartesian fibration whose fibres are equivalent, and not isomorphic, to a point as soon
as `A` has two elements, and in which coCartesian lifts are not unique.  It serves as a test
object for notions that ask for equivalences of fibres.

## Main results

* `InfinityCat.ThickPoint.isEquivalence_pi_lift_id`: the diagonal map to a power is an
  equivalence.
* `InfinityCat.ThickPoint.not_injective_pi_lift_of_isEmpty`: a map from a fibre of the
  projection to a product over an empty family is not injective on vertices when `A` has two
  elements.
* `InfinityCat.ThickPoint.exists_ne_isCoCartesianEdge_fst`: every edge of `S` has two different
  coCartesian lifts with the same source when `A` has two elements.
-/

namespace InfinityCat

namespace ThickPoint

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

/-- The diagonal functor from the category with objects the elements of a nonempty type and
exactly one morphism between any two objects to a power of it is an equivalence of
categories. -/
theorem isEquivalence_pi'_id (ι : Type) (A : Type u) [Nonempty A] :
    (Functor.pi' fun _ : ι => 𝟭 (Codiscrete A)).IsEquivalence where
  faithful := ⟨fun _ => rfl⟩
  full := ⟨fun _ => ⟨⟨⟩, rfl⟩⟩
  essSurj := ⟨fun _ => ⟨Codiscrete.mk (Classical.arbitrary A),
    ⟨⟨fun _ => ⟨⟩, fun _ => ⟨⟩, rfl, rfl⟩⟩⟩⟩

/-- The diagonal map from the nerve of the category with objects the elements of a nonempty
type and exactly one morphism between any two objects to a power of it is an equivalence. -/
theorem isEquivalence_pi_lift_id (ι : Type) (A : Type u) [Nonempty A] :
    IsEquivalence (Pi.lift fun _ : ι => 𝟙 (nerve (Codiscrete A))) := by
  have := isEquivalence_pi'_id ι A
  have := isIso_pi_lift_nerveMap_eval fun _ : ι => Codiscrete A
  have h := (EquivalenceSanity.isEquivalence_nerveMap
    (Functor.pi' fun _ : ι => 𝟭 (Codiscrete A)).asEquivalence).iso_comp_iso (Iso.refl _)
      (asIso (Pi.lift fun i => nerveMap (Pi.eval (fun _ : ι => Codiscrete A) i)))
  have e : (Iso.refl (nerve (Codiscrete A))).hom ≫
      nerveMap (Functor.pi' fun _ : ι => 𝟭 (Codiscrete A)).asEquivalence.functor ≫
        (asIso (Pi.lift fun i => nerveMap (Pi.eval (fun _ : ι => Codiscrete A) i))).hom =
      Pi.lift fun _ : ι => 𝟙 (nerve (Codiscrete A)) :=
    Pi.hom_ext _ _ fun i => by
      simp
      rfl
  rwa [e] at h

/-- Two vertices of a product of simplicial sets over an empty family are equal. -/
theorem eq_of_isEmpty_pi {ι : Type} [IsEmpty ι] (Z : ι → SSet.{u})
    (x y : (∏ᶜ Z : SSet.{u}) _⦋0⦌) : x = y :=
  yonedaEquiv.symm.injective (Pi.hom_ext _ _ fun i => isEmptyElim i)

variable (S : SSet.{u}) (A : Type u)

/-- The object of the fibre over a vertex `s` of the projection of the product of `S` with the
nerve of the category with objects the elements of `A` and exactly one morphism between any
two objects that is given by an element of `A`. -/
def fibreVertex (s : S _⦋0⦌) (a : A) :
    (fibre (fst S (nerve (Codiscrete A))) s : SSet.{u}) _⦋0⦌ :=
  ⟨(s, nerveEquiv.symm ⟨a⟩), (vertex_mem_fibre_iff _ _ _).2 rfl⟩

/-- Different elements of `A` give different objects of the fibre. -/
theorem fibreVertex_injective (s : S _⦋0⦌) : Function.Injective (fibreVertex S A s) :=
  fun _ _ h => congrArg (fun x => (nerveEquiv x.1.2).as) h

/-- A map from a fibre of the projection of the product of `S` with the nerve of the category
with objects the elements of `A` and exactly one morphism between any two objects to a product
over an empty family is not injective on objects as soon as `A` has two elements: the fibre
has the elements of `A` as objects, and the product is a point. -/
theorem not_injective_pi_lift_of_isEmpty [Nontrivial A] (s : S _⦋0⦌) {ι : Type} [IsEmpty ι]
    (Z : ι → SSet.{u})
    (F : ∀ i, (fibre (fst S (nerve (Codiscrete A))) s : SSet.{u}) ⟶ Z i) :
    ¬ Function.Injective ((Pi.lift F).app (op ⦋0⦌)) := by
  intro hinj
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact hab (fibreVertex_injective S A s (hinj (eq_of_isEmpty_pi _ _ _)))

/-- In the product of `S` with the nerve of the category with objects the elements of `A` and
exactly one morphism between any two objects, where `A` has two elements, coCartesian lifts
are not unique: every edge of `S` has two different coCartesian lifts with the same source. -/
theorem exists_ne_isCoCartesianEdge_fst [Nontrivial A] (f : S _⦋1⦌) :
    ∃ e e' : (S ⊗ nerve (Codiscrete A) : SSet.{u}) _⦋1⦌, e ≠ e' ∧
      (S ⊗ nerve (Codiscrete A)).δ 1 e = (S ⊗ nerve (Codiscrete A)).δ 1 e' ∧
      (fst S (nerve (Codiscrete A))).app _ e = f ∧
      (fst S (nerve (Codiscrete A))).app _ e' = f ∧
      IsCoCartesianEdge (fst S (nerve (Codiscrete A))) e ∧
      IsCoCartesianEdge (fst S (nerve (Codiscrete A))) e' := by
  have := HigherCat.kanComplex_nerve_codiscrete A
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  let g : (Codiscrete.mk a) ⟶ (Codiscrete.mk a) := ⟨⟩
  let g' : (Codiscrete.mk a) ⟶ (Codiscrete.mk b) := ⟨⟩
  refine ⟨(f, (nerve.edgeMk g).edge), (f, (nerve.edgeMk g').edge), fun h => ?_,
    Prod.ext rfl ((nerve.edgeMk g).src_eq.trans (nerve.edgeMk g').src_eq.symm), rfl, rfl,
    isCoCartesianEdge_fst _ _ _, isCoCartesianEdge_fst _ _ _⟩
  have h' := congrArg (fun e : (S ⊗ nerve (Codiscrete A) : SSet.{u}) _⦋1⦌ =>
    (nerveEquiv ((nerve (Codiscrete A)).δ 0 e.2)).as) h
  exact hab (by
    simpa only [(nerve.edgeMk g).tgt_eq, (nerve.edgeMk g').tgt_eq, Equiv.apply_symm_apply]
      using h')

end ThickPoint

end InfinityCat
