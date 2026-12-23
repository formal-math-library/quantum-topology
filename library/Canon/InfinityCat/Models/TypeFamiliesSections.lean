import Canon.InfinityCat.LaxSymmetricMonoidalFunctor
import Canon.InfinityCat.Models.TypeFamiliesCoCartesian
import Canon.InfinityCat.Models.TypeProductsFree

/-!
# Sections of the nerve of finite families of types

The functor from finite families of types to pointed finite sets has sections.  A type `X`
gives the section of the constant families at `X`, with the identity of `X` as map between
members; its edges over the pointed maps under which every point other than the base point has
exactly one preimage are coCartesian, and its edge over the map that folds `{*, 1, 2}` onto
`{*, 1}` is the fold map, which is not coCartesian.  The pointed finite sets themselves, as
types, give a section that does not send the edge of `ρ^0` out of `{*, 1, 2}` to a coCartesian
edge.

## Main definitions and results

* `InfinityCat.TypeFam.constSection X`,
  `InfinityCat.TypeFam.isCoCartesianEdge_constSection_of_isInert`,
  `InfinityCat.TypeFam.not_isCoCartesianEdge_constSection_fold`.
* `InfinityCat.TypeFam.optionSection`,
  `InfinityCat.TypeFam.not_isCoCartesianEdge_optionSection_rho`.
* `InfinityCat.TypeProd.free_map_constSection_fold`: the functor of a commutative monoid `A`
  sends the edge of the constant section at a point over the map that folds `{*, 1, 2}` onto
  `{*, 1}` to the addition of `A`.
-/

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace TypeFam

/-- The section of the functor from finite families of types to pointed finite sets given by a
type `X`: it sends `{*, 1, …, n}` to the family of `n` copies of `X`, and a pointed map `α` to
the morphism that sends the copy of index `i` identically to the copy of index `α i`, where
this is not the base point. -/
def constSection (X : Type) : FinPtd.{1} ⥤ TypeFam where
  obj n := ⟨n.card, fun _ => X⟩
  map {m n} α := ⟨(α, fun x => (α x.1).map fun j => ⟨j, x.2⟩), fun x => by
    cases h : α x.1 <;> simp [h]⟩
  map_id n := hom_ext rfl rfl
  map_comp {l m n} α β := hom_ext rfl (funext fun x => by
    change ((α x.1).bind β).map (fun j => (⟨j, x.2⟩ : Σ _ : Fin n.card, X)) =
      ((α x.1).map fun j => (⟨j, x.2⟩ : Σ _ : Fin m.card, X)).bind
        fun y => (β y.1).map fun k => ⟨k, y.2⟩
    cases α x.1 <;> rfl)

/-- The nerve of the section of a type is a section of the map to the nerve of pointed finite
sets. -/
theorem nerveMap_constSection_comp_proj (X : Type) :
    nerveMap (constSection X) ≫ proj = 𝟙 NFin.{1} :=
  rfl

/-- The edges of the section of a type over the inert pointed maps are coCartesian. -/
theorem isCoCartesianEdge_constSection_of_isInert (X : Type) {m n : FinPtd.{1}} (α : m ⟶ n)
    (hα : FinPtd.IsInert α) :
    IsCoCartesianEdge proj (ComposableArrows.mk₁ ((constSection X).map α)) := by
  refine isCoCartesianEdge_of_bijective _ fun y => ?_
  obtain ⟨i, hi, hu⟩ := hα y.1
  refine ⟨⟨i, y.2⟩, ?_, ?_⟩
  · change (α i).map (fun j => (⟨j, y.2⟩ : Σ _ : Fin n.card, X)) = some y
    rw [hi]
    rfl
  · rintro ⟨i', a⟩ h
    have h' : (α i').map (fun j => (⟨j, a⟩ : Σ _ : Fin n.card, X)) = some y := h
    obtain ⟨j, hj, hy⟩ := Option.map_eq_some_iff.1 h'
    obtain rfl : y = ⟨j, a⟩ := hy.symm
    obtain rfl := hu i' hj
    rfl

/-- The edge of the section of a nonempty type over the pointed map that folds `{*, 1, 2}`
onto `{*, 1}` is not coCartesian: both copies of the type are sent onto the one copy. -/
theorem not_isCoCartesianEdge_constSection_fold (X : Type) [Nonempty X] :
    ¬ IsCoCartesianEdge proj
      (ComposableArrows.mk₁ ((constSection X).map (FinPtd.fold.{1} 2))) := by
  intro h
  obtain ⟨a⟩ := ‹Nonempty X›
  obtain ⟨x, -, hu⟩ := existsUnique_of_isCoCartesianEdge _ h ⟨(0 : Fin 1), a⟩
  have h0 := hu ⟨(0 : Fin 2), a⟩ rfl
  have h1 := hu ⟨(1 : Fin 2), a⟩ rfl
  exact absurd (congrArg Sigma.fst (h0.trans h1.symm)) (show (0 : Fin 2) ≠ 1 by decide)

/-- The section of the functor from finite families of types to pointed finite sets given by
the pointed finite sets themselves: it sends `{*, 1, …, n}` to the family of `n` copies of the
type of its points, and a pointed map `α` to the morphism that applies `α` to the points of
the copies whose index is not sent to the base point. -/
def optionSection : FinPtd.{1} ⥤ TypeFam where
  obj n := ⟨n.card, fun _ => Option (Fin n.card)⟩
  map {m n} α := ⟨(α, fun x => (α x.1).map fun j => ⟨j, x.2.bind α⟩), fun x => by
    cases h : α x.1 <;> simp [h]⟩
  map_id n := hom_ext rfl (funext fun x => by
    change some (⟨x.1, x.2.bind some⟩ : Σ _ : Fin n.card, Option (Fin n.card)) = some x
    rw [Option.bind_fun_some])
  map_comp {l m n} α β := hom_ext rfl (funext fun x => by
    change ((α x.1).bind β).map
        (fun j => (⟨j, x.2.bind fun i => (α i).bind β⟩ : Σ _ : Fin n.card, Option (Fin n.card))) =
      ((α x.1).map fun j => (⟨j, x.2.bind α⟩ : Σ _ : Fin m.card, Option (Fin m.card))).bind
        fun y => (β y.1).map fun k => ⟨k, y.2.bind β⟩
    cases α x.1 with
    | none => rfl
    | some j =>
      change (β j).map _ = (β j).map _
      rw [Option.bind_assoc])

/-- The nerve of the section of the pointed finite sets themselves is a section of the map to
the nerve of pointed finite sets. -/
theorem nerveMap_optionSection_comp_proj :
    nerveMap optionSection ≫ proj = 𝟙 NFin.{1} :=
  rfl

/-- The edge of the section of the pointed finite sets themselves over `ρ^0` out of
`{*, 1, 2}` is not coCartesian: the map `ρ^0` between the types of points sends two points to
the base point. -/
theorem not_isCoCartesianEdge_optionSection_rho :
    ¬ IsCoCartesianEdge proj
      (ComposableArrows.mk₁ (optionSection.map (FinPtd.rho.{1} 2 0))) := by
  intro h
  obtain ⟨x, -, hu⟩ := existsUnique_of_isCoCartesianEdge _ h ⟨(0 : Fin 1), none⟩
  have h0 := hu ⟨(0 : Fin 2), none⟩ rfl
  have h1 := hu ⟨(0 : Fin 2), some 1⟩ rfl
  have h2 : (none : Option (Fin 2)) = some 1 := eq_of_heq (Sigma.mk.inj (h0.trans h1.symm)).2
  exact absurd h2 (by simp)

end TypeFam

namespace TypeProd

variable (A : Type) [AddCommMonoid A]

/-- The morphism from the pair of two copies of the finitely supported functions from a point
to a commutative monoid `A`, that is of two copies of `A`, to one copy, over the pointed map
that folds `{*, 1, 2}` onto `{*, 1}`: the addition of `A`. -/
noncomputable def addHom : (⟨2, fun _ => PUnit →₀ A⟩ : TypeProd) ⟶ ⟨1, fun _ => PUnit →₀ A⟩ :=
  ⟨fun _ => some 0, fun _ x => x 0 (congrArg some (Subsingleton.elim _ _)) +
    x 1 (congrArg some (Subsingleton.elim _ _))⟩

/-- The morphism of families of types from two copies of a point to one copy, over the pointed
map that folds `{*, 1, 2}` onto `{*, 1}`. -/
def foldPoint : (⟨2, fun _ => PUnit⟩ : TypeFam) ⟶ ⟨1, fun _ => PUnit⟩ :=
  ⟨(fun _ => some 0, fun x => some ⟨0, x.2⟩), fun _ => rfl⟩

/-- The map between the products of the families of finitely supported functions given by the
morphism from two copies of a point to one copy is the addition. -/
theorem freeMap_foldPoint (z : Fin 2 → (PUnit →₀ A)) (j : Fin 1) :
    freeMap A foldPoint z j = z 0 + z 1 := by
  refine Finsupp.ext fun u => ?_
  rw [freeMap_apply]
  have hz : (Finsupp.sigmaFinsuppEquivPiFinsupp.symm z : (Σ _ : Fin 2, PUnit) →₀ A) =
      Finsupp.single ⟨(0 : Fin 2), PUnit.unit⟩ (z (0 : Fin 2) PUnit.unit) +
        Finsupp.single ⟨(1 : Fin 2), PUnit.unit⟩ (z (1 : Fin 2) PUnit.unit) := by
    refine Finsupp.ext fun ⟨i, v⟩ => ?_
    rw [sigmaFinsuppEquivPiFinsupp_symm_apply (X := ⟨2, fun _ => PUnit⟩), Finsupp.add_apply]
    fin_cases i
    · simp
    · simp
  have h0 : foldPoint.1.2 ⟨(0 : Fin 2), PUnit.unit⟩ = some ⟨j, u⟩ :=
    congrArg some (Sigma.ext (Subsingleton.elim _ _) (heq_of_eq rfl))
  have h1 : foldPoint.1.2 ⟨(1 : Fin 2), PUnit.unit⟩ = some ⟨j, u⟩ :=
    congrArg some (Sigma.ext (Subsingleton.elim _ _) (heq_of_eq rfl))
  rw [hz, Finsupp.mapPartial_add, Finsupp.mapPartial_single_of_eq_some h0,
    Finsupp.mapPartial_single_of_eq_some h1, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_same]

/-- The functor of a commutative monoid `A` sends the edge of the section of a point over the
pointed map that folds `{*, 1, 2}` onto `{*, 1}` to the addition of `A`. -/
theorem free_map_constSection_fold :
    (free A).map ((TypeFam.constSection PUnit).map (FinPtd.fold.{1} 2)) = addHom A := by
  refine hom_ext rfl fun (j : Fin 1)
    (x : ∀ i : Fin 2, some (0 : Fin 1) = some j → (PUnit →₀ A)) => ?_
  refine (freeMap_foldPoint A (extend (fun _ : Fin 2 => some (0 : Fin 1)) j x) j).trans ?_
  rw [extend_of_eq x (i := (0 : Fin 2)) (congrArg some (Subsingleton.elim _ _)),
    extend_of_eq x (i := (1 : Fin 2)) (congrArg some (Subsingleton.elim _ _))]
  rfl

end TypeProd

end InfinityCat
