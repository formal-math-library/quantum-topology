import Canon.Lemmas.ComplementaryLemmas.PartialFamilies.Monoidal

/-!
# The disjoint union of a family

The disjoint union is a functor from the finite families of finite sets to the sets and relations:
a morphism of families gives the relation that it has on partial families with one element.  It
exhibits a family as the product of its members, and is an equivalence on families with one member.
But the tensor product of two sets is bigger than their disjoint union.

## Main definitions and results

* `ComplementaryLemmas.PartialFamilies.Family.union`: the functor.
* `ComplementaryLemmas.PartialFamilies.Family.isEquivalence_one_comp_union`: families with one member.
* `ComplementaryLemmas.PartialFamilies.Family.bijective_comp_union_map_evalHom`: products.
* `ComplementaryLemmas.PartialFamilies.Family.not_isIso_union_map`: the tensor product is not
  the disjoint union.
-/

open CategoryTheory InfinityCat

namespace ComplementaryLemmas.PartialFamilies

open Relations (Rel)

namespace Family

variable {X Y : Family}

/-- The elements of the members of a family. -/
abbrev Element (X : Family) : Type := Σ i, Fin (X.mem i)

/-- The partial families with one element are the elements. -/
theorem single_eq_single_iff {p q : X.Element} : single p.1 p.2 = single q.1 q.2 ↔ p = q := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  obtain ⟨i, a⟩ := p
  obtain ⟨j, b⟩ := q
  obtain rfl : i = j := by
    by_contra hij
    exact single_self_ne_none i a ((congrFun h i).trans (single_of_ne hij b))
  exact congrArg (Sigma.mk i) (single_injective i h)

/-- A morphism relates a partial family with one element only to such families. -/
theorem total_single_left_iff {f : Hom X Y} {p : X.Element} {y : Y.Part} :
    f.Total (single p.1 p.2) y ↔
      ∃ q : Y.Element, f.rel q.1 (single p.1 p.2) q.2 ∧ y = single q.1 q.2 := by
  refine ⟨fun h => ?_, fun ⟨q, h, hq⟩ => hq ▸ total_single_iff.2 h⟩
  obtain ⟨i, a⟩ := p
  cases hi : f.index i with
  | none => exact absurd (h.none_left i hi) (single_self_ne_none i a)
  | some j =>
    have key : ∀ k, y k ≠ none → k = j := fun k hk => by
      obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 hk
      obtain ⟨l, hl⟩ := f.exists_ne (h.rel k b hb)
      have hlk := f.index_eq (h.rel k b hb) l hl
      rw [restrict, if_pos hlk] at hl
      obtain rfl : l = i := by
        by_contra hli
        exact hl (single_of_ne hli a)
      exact Option.some.inj (hlk.symm.trans hi)
    obtain ⟨b, rfl⟩ := exists_eq_single key
      ⟨j, fun hj => single_self_ne_none i a (h.none_right j hj i hi)⟩
    exact ⟨⟨j, b⟩, total_single_iff.1 h, rfl⟩

/-- The disjoint union of a family of sets, as a functor to the sets and relations. -/
def union : Family ⥤ Relations Element where
  obj X := X
  map f := Relations.ofRel fun p q => f.rel q.1 (single p.1 p.2) q.2
  map_id X := Relations.hom_ext fun p q => single_eq_single_iff
  map_comp f g := Relations.hom_ext fun p r => by
    refine ⟨fun ⟨y, h, h'⟩ => ?_, fun ⟨q, h, h'⟩ => ⟨_, total_single_iff.2 h, h'⟩⟩
    obtain ⟨q, hq, rfl⟩ := total_single_left_iff.1 h
    exact ⟨q, hq, h'⟩

theorem rel_union_map {f : X ⟶ Y} {p : X.Element} {q : Y.Element} :
    Rel (union.map f) p q ↔ f.rel q.1 (single p.1 p.2) q.2 :=
  Iff.rfl

/-- On families with one member the disjoint union is an equivalence. -/
instance isEquivalence_one_comp_union : (one ⋙ union).IsEquivalence where
  faithful := ⟨fun {A B φ ψ} h => Relations.hom_ext fun a b => by
    have key : ∀ χ : A ⟶ B, Rel ((one ⋙ union).map χ) ⟨(0 : Fin 1), a⟩ ⟨(0 : Fin 1), b⟩ ↔
      Rel χ a b := fun χ => rel_fam_map_single (φ := toTuple.map χ)
    rw [← key φ, ← key ψ, h]⟩
  full := ⟨fun {A B} R => ⟨Relations.ofRel fun a b => Rel R ⟨(0 : Fin 1), a⟩ ⟨(0 : Fin 1), b⟩,
    Relations.hom_ext fun ⟨i, a⟩ ⟨j, b⟩ => by
      obtain rfl : i = j := Subsingleton.elim (α := Fin 1) i j
      obtain rfl : (0 : Fin 1) = i := Subsingleton.elim (α := Fin 1) 0 i
      exact rel_fam_map_single⟩⟩
  essSurj := ⟨fun X => ⟨Nat.card (Element X), ⟨InducedCategory.isoMk (RelCat.graphFunctor.mapIso
    ((Equiv.uniqueSigma fun _ : Fin 1 => Fin (Nat.card (Element X))).trans
      (Finite.equivFin (Element X)).symm).toIso)⟩⟩⟩

/-- **The disjoint union of a family is the product of its members.** -/
theorem bijective_comp_union_map_evalHom {n : ℕ} (X : Fin n → FinRel) (Z : Relations Element) :
    Function.Bijective fun (h : Z ⟶ union.obj ((fam n).obj X)) i =>
      h ≫ union.map (evalHom i X) := by
  have key : ∀ (h : Z ⟶ union.obj ((fam n).obj X)) {i : Fin n} {z : Element Z} {b : Fin (X i)},
      Rel (h ≫ union.map (evalHom i X)) z ⟨(0 : Fin 1), b⟩ ↔
        Rel h z (⟨i, b⟩ : Element ((fam n).obj X)) := fun h i z b =>
    ⟨fun ⟨q, hq, hb⟩ => single_eq_single_iff (X := ⟨n, X⟩) (q := ⟨i, b⟩).1 hb ▸ hq,
      fun hq => ⟨_, hq, rfl⟩⟩
  refine ⟨fun h h' e => Relations.hom_ext fun z ⟨i, b⟩ => ?_, fun g => ?_⟩
  · exact (key h).symm.trans
      ((iff_of_eq (congrArg (fun g => Rel g z ⟨(0 : Fin 1), b⟩) (congrFun e i))).trans (key h'))
  · refine ⟨Relations.ofRel fun z q => Rel (g q.1) z ⟨(0 : Fin 1), q.2⟩, funext fun i =>
      Relations.hom_ext fun z ⟨j, b⟩ => ?_⟩
    obtain rfl : (0 : Fin 1) = j := Subsingleton.elim (α := Fin 1) 0 j
    exact key _

/-- **The tensor product of a family with two nonempty members is not the disjoint union.** -/
theorem not_isIso_union_map {f : X ⟶ Y} (hf : Hom.IsPushforward f) {i j : Fin X.card} (hij : i ≠ j)
    {k : Fin Y.card} (hi : f.index i = some k) (hj : f.index j = some k) (a : Fin (X.mem i))
    (b : Fin (X.mem j)) : ¬ IsIso (union.map f) := by
  intro h
  let x : X.Part := Function.update (single i a) j (some b)
  have hxi : x i ≠ none := by
    rw [show x i = single i a i from Function.update_of_ne hij _ _]
    exact single_self_ne_none i a
  have hxj : x j ≠ none := by
    rw [show x j = some b from Function.update_self ..]
    simp
  obtain ⟨c, hc⟩ := hf.exists_right (j := k) (x := x) (fun l hl => by
    by_cases hlj : l = j
    · exact hlj ▸ hj
    · obtain rfl : l = i := by
        by_contra hli
        exact hl ((Function.update_of_ne hlj _ _).trans (single_of_ne hli a))
      exact hi) ⟨i, hxi⟩
  obtain ⟨p, -, hp⟩ : Rel (inv (union.map f) ≫ union.map f) ⟨k, c⟩ ⟨k, c⟩ := by
    rw [IsIso.inv_hom_id]
    exact rfl
  have key : ∀ l, x l ≠ none → l = p.1 := fun l hl => by
    by_contra h'
    exact hl ((congrFun (hf.left_unique hc hp) l).trans (single_of_ne h' _))
  exact hij ((key i hxi).trans (key j hxj).symm)

end Family

end ComplementaryLemmas.PartialFamilies
