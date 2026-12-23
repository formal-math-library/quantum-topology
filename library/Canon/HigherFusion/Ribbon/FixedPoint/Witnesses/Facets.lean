import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Families
import Canon.Lemmas.HigherCat.CoherentExhaust
import Canon.Lemmas.Supplements.HigherCat.ElementsFibrant

/-!
# Sections of a diagram on simplices over a union of facets

Let all the maps of an injectively fibrant diagram on the simplices of a simplicial set be weak
equivalences.  Then its value at a simplex is equivalent to the space of its sections over the union
of some facets of the simplex, but not all, for instance over a horn: the facets are added one by
one, and a facet meets the union of the others in such a union again.

## Main definitions

* `Supplements.missing a I`: the arrows from the simplex `a` whose operators miss a vertex in `I`.

## Main results

* `Supplements.isPushout_missing`: the facets are glued along unions of their facets.
* `Supplements.rlp_monomorphisms_missing`: restriction to a union of facets lifts against
  monomorphisms.
-/

open CategoryTheory Simplicial Opposite HigherCat Limits
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

variable {X : SSet.{0}} {n : ℕ}

/-- The arrows from a simplex whose operators miss one of some vertices. -/
def missing (a : X _⦋n⦌) (I : Finset (Fin (n + 1))) :
    Subfunctor (coyoneda.obj (op (X.elementsMk (op ⦋n⦌) a))) where
  obj w := {f | ∃ i ∈ I, i ∉ Set.range f.1.unop.toOrderHom}
  map := by
    rintro w w' g f ⟨i, hi, h⟩
    exact ⟨i, hi, fun ⟨j, hj⟩ => h ⟨g.1.unop.toOrderHom j, hj⟩⟩

/-- Arrows that miss one of some vertices miss one of more vertices. -/
theorem missing_mono (a : X _⦋n⦌) {I I' : Finset (Fin (n + 1))} (h : I ⊆ I') :
    missing a I ≤ missing a I' := fun _ _ ⟨i, hi, hf⟩ => ⟨i, h hi, hf⟩

/-! ### The arrows from a facet -/

section Facet

variable (a : X _⦋n + 1⦌) (i : Fin (n + 2)) {w : X.Elements} {I : Finset (Fin (n + 2))}

/-- The arrow from a simplex to its facet. -/
abbrev facetArrow : X.elementsMk (op ⦋n + 1⦌) a ⟶ X.elementsMk (op ⦋n⦌) (X.δ i a) :=
  elementsPush X (SimplexCategory.δ i).op a

/-- An arrow whose operator misses a vertex factors through the opposite facet. -/
theorem exists_facetArrow_comp (f : X.elementsMk (op ⦋n + 1⦌) a ⟶ w)
    (h : i ∉ Set.range f.1.unop.toOrderHom) : ∃ g, facetArrow a i ≫ g = f := by
  obtain ⟨θ, hθ⟩ := SimplexCategory.eq_comp_δ_of_not_surjective' f.1.unop i fun x hx => h ⟨x, hx⟩
  have e : f.1 = (SimplexCategory.δ i).op ≫ θ.op := congrArg Quiver.Hom.op hθ
  refine ⟨⟨θ.op, (X.map_comp_apply _ _ a).symm.trans ?_⟩, Subtype.ext e.symm⟩
  rw [← e]
  exact f.2

/-- The factorisation through a facet is unique. -/
theorem facetArrow_comp_injective {f g : X.elementsMk (op ⦋n⦌) (X.δ i a) ⟶ w}
    (h : facetArrow a i ≫ f = facetArrow a i ≫ g) : f = g :=
  Subtype.ext (Quiver.Hom.unop_inj ((cancel_mono (SimplexCategory.δ i)).1
    (congrArg (fun f => f.1.unop) h)))

/-- An arrow from a facet misses one of some other vertices of the simplex when it misses one of
them as vertices of the facet. -/
theorem facetArrow_comp_mem_iff {f : X.elementsMk (op ⦋n⦌) (X.δ i a) ⟶ w} (hi : i ∉ I) :
    facetArrow a i ≫ f ∈ (missing a I).obj w ↔ f ∈ (missing (X.δ i a)
      (I.preimage i.succAbove Fin.succAbove_right_injective.injOn)).obj w := by
  constructor
  · rintro ⟨j, hj, h⟩
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (ne_of_mem_of_not_mem hj hi)
    exact ⟨k, Finset.mem_preimage.2 hj, fun ⟨l, hl⟩ => h ⟨l, congrArg i.succAbove hl⟩⟩
  · rintro ⟨k, hk, h⟩
    exact ⟨_, Finset.mem_preimage.1 hk, fun ⟨l, hl⟩ => h ⟨l, Fin.succAbove_right_injective hl⟩⟩

/-- The arrows from a facet, as arrows whose operators miss the opposite vertex. -/
def fromFacet (hi : i ∈ I) :
    coyoneda.obj (op (X.elementsMk (op ⦋n⦌) (X.δ i a))) ⟶ (missing a I).toFunctor where
  app w := ↾fun f => ⟨facetArrow a i ≫ f, i, hi, fun ⟨_, hj⟩ => i.succAbove_ne _ hj⟩
  naturality w w' g := by
    ext f
    exact Subtype.ext (Category.assoc _ _ _).symm

/-- The arrows from a facet that miss one of some other vertices. -/
def fromFacetMissing (hi : i ∉ I) :
    (missing (X.δ i a) (I.preimage i.succAbove Fin.succAbove_right_injective.injOn)).toFunctor ⟶
      (missing a I).toFunctor where
  app w := ↾fun f => ⟨facetArrow a i ≫ f.1, (facetArrow_comp_mem_iff a i hi).2 f.2⟩
  naturality w w' g := by
    ext f
    exact Subtype.ext (Category.assoc _ _ _).symm

instance : IsIso (fromFacet a i (Finset.mem_insert_self i ∅)) := by
  have (w : X.Elements) : IsIso ((fromFacet a i (Finset.mem_insert_self i ∅)).app w) :=
    (isIso_iff_bijective _).2
      ⟨fun f g h => facetArrow_comp_injective a i (congrArg Subtype.val h), fun ⟨f, j, hj, hf⟩ => by
        obtain rfl := Finset.mem_singleton.1 hj
        obtain ⟨g, rfl⟩ := exists_facetArrow_comp a j f hf
        exact ⟨g, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- The arrows that miss one more vertex are glued from those that miss one of the others and from
the arrows from the opposite facet. -/
theorem isPushout_missing (hi : i ∉ I) :
    IsPushout (missing (X.δ i a) (I.preimage i.succAbove Fin.succAbove_right_injective.injOn)).ι
      (fromFacetMissing a i hi) (fromFacet a i (Finset.mem_insert_self i I))
      (Subfunctor.homOfLe (missing_mono a (Finset.subset_insert i I))) := by
  refine .of_forall_isPushout_app fun w => ?_
  have : Mono ((fromFacet a i (Finset.mem_insert_self i I)).app w) :=
    (mono_iff_injective _).2 fun f g h => facetArrow_comp_injective a i (congrArg Subtype.val h)
  refine Types.isPushout_of_isPullback_of_mono'
    (r := (fromFacet a i (Finset.mem_insert_self i I)).app w)
    ((Types.isPullback_iff _ _ _ _).2 ⟨rfl, ?_, ?_⟩) ?_ ?_
  · rintro f g ⟨h, -⟩
    exact Subtype.ext h
  · rintro f ⟨g, hg⟩ h
    obtain rfl : facetArrow a i ≫ f = g := congrArg Subtype.val h
    exact ⟨⟨f, (facetArrow_comp_mem_iff a i hi).1 hg⟩, rfl, rfl⟩
  · refine Set.eq_univ_of_forall ?_
    rintro ⟨f, j, hj, hf⟩
    obtain rfl | hj := Finset.mem_insert.1 hj
    · obtain ⟨g, rfl⟩ := exists_facetArrow_comp a j f hf
      exact .inl ⟨g, rfl⟩
    · exact .inr ⟨⟨f, j, hj, hf⟩, rfl⟩
  · exact fun f g _ _ h => Subtype.ext (congrArg Subtype.val h :)

end Facet

/-! ### Restriction to a union of facets -/

variable {W : X.Elements ⥤ SSet.{0}}

/-- The value at a simplex is equivalent to the sections over the union of some facets, but not
all. -/
theorem isWeakEquivalence_familySpace_missing (hW : IsInjectivelyFibrant W)
    (hc : ∀ {w w' : X.Elements} (f : w ⟶ w'), IsWeakEquivalence (W.map f)) (a : X _⦋n⦌)
    (I : Finset (Fin (n + 1))) (hI : I.Nonempty) (hI' : I ≠ Finset.univ) :
    IsWeakEquivalence ((familySpace W).map (missing a I).ι.op) := by
  induction hm : I.card using Nat.strong_induction_on generalizing n a I with | _ m ih
  obtain _ | n := n
  · have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    exact (hI' hI.eq_univ).elim
  obtain ⟨i, hi⟩ := hI
  obtain ⟨I, hi', rfl⟩ : ∃ I' : Finset (Fin (n + 2)), i ∉ I' ∧ I = insert i I' :=
    ⟨I.erase i, Finset.notMem_erase i I, (Finset.insert_erase hi).symm⟩
  have hcard : I.card < m := by
    rw [← hm, Finset.card_insert_of_notMem hi']
    exact Nat.lt_succ_self _
  obtain rfl | ⟨j, hj⟩ := I.eq_empty_or_nonempty
  · refine .of_comp_right (isWeakEquivalence_of_isIso
      ((familySpace W).map (fromFacet a i (Finset.mem_insert_self i ∅)).op)) ?_
    rw [← Functor.map_comp]
    exact isWeakEquivalence_familySpace_coyoneda (hc (facetArrow a i))
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (ne_of_mem_of_not_mem hj hi')
    obtain ⟨k, hk⟩ : ∃ k, k ∉ insert i I := by
      by_contra! h
      exact hI' (Finset.eq_univ_of_forall h)
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq
      (ne_of_mem_of_not_mem (Finset.mem_insert_self i I) hk).symm
    have h₁ := ih I.card hcard a I ⟨_, hj⟩
      (fun h => hk (Finset.mem_insert_of_mem (h ▸ Finset.mem_univ _))) rfl
    have h₂ := ih _ (lt_of_le_of_lt (Finset.card_le_card_of_injOn i.succAbove
      (fun _ h => Finset.mem_preimage.1 h) Fin.succAbove_right_injective.injOn) hcard) (X.δ i a)
      (I.preimage i.succAbove Fin.succAbove_right_injective.injOn) ⟨j, Finset.mem_preimage.2 hj⟩
      (fun h => hk (Finset.mem_insert_of_mem (Finset.mem_preimage.1 (h ▸ Finset.mem_univ k)))) rfl
    have h₃ := isWeakEquivalence_of_rlp_monomorphisms (MorphismProperty.of_isPullback
      ((isPushout_missing a i hi').flip.op.map (familySpace W))
      (rlp_monomorphisms_familySpace hW h₂))
    refine .of_comp_right h₃ ?_
    rw [← Functor.map_comp]
    exact h₁

/-- **Restriction to a union of facets.** If all the maps of an injectively fibrant diagram on the
simplices of a simplicial set are weak equivalences, restriction from a simplex to the union of some
of its facets, but not all, lifts against monomorphisms. -/
theorem rlp_monomorphisms_missing (hW : IsInjectivelyFibrant W)
    (hc : ∀ {w w' : X.Elements} (f : w ⟶ w'), IsWeakEquivalence (W.map f)) (a : X _⦋n⦌)
    (I : Finset (Fin (n + 1))) (hI : I.Nonempty) (hI' : I ≠ Finset.univ) :
    (MorphismProperty.monomorphisms SSet.{0}).rlp ((familySpace W).map (missing a I).ι.op) :=
  rlp_monomorphisms_familySpace hW (isWeakEquivalence_familySpace_missing hW hc a I hI hI')

end Supplements
