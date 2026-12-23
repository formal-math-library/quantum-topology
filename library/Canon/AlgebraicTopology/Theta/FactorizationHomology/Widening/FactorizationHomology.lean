import Canon.AlgebraicTopology.Theta.FactorizationHomology

namespace FactorizationHomologyWidening

open CategoryTheory Limits Opposite MonoidalCategory Simplicial

/-- The class of nonempty subsets of `Bool`.

Catalogue: qt-def-factorization-homology. -/
def nonemptySets : ObjectProperty (Set Bool) := fun S => S ≠ ∅

/-- The square `∅ → {false}, ∅ → {true}, {false} → univ, {true} → univ` in the poset `Set Bool`.

Catalogue: qt-def-factorization-homology. -/
def meetSquare : Square (Set Bool) where
  X₁ := ∅
  X₂ := {false}
  X₃ := {true}
  X₄ := Set.univ
  f₁₂ := homOfLE (Set.empty_subset _)
  f₁₃ := homOfLE (Set.empty_subset _)
  f₂₄ := homOfLE (Set.subset_univ _)
  f₃₄ := homOfLE (Set.subset_univ _)
  fac := Subsingleton.elim _ _

/-- `meetSquare` is a pullback square: `{false} ∩ {true} = ∅`.

Catalogue: qt-def-factorization-homology. -/
theorem meetSquare_isPullback : meetSquare.IsPullback :=
  IsPullback.of_isLimit' ⟨Subsingleton.elim _ _⟩ (PullbackCone.IsLimit.mk _
    (fun s => homOfLE fun x hx => by
      have h1 : x ∈ ({false} : Set Bool) := leOfHom s.fst hx
      have h2 : x ∈ ({true} : Set Bool) := leOfHom s.snd hx
      rw [Set.mem_singleton_iff] at h1 h2
      exact absurd (h1.symm.trans h2) (by decide))
    (fun _ => Subsingleton.elim _ _) (fun _ => Subsingleton.elim _ _)
    (fun _ _ _ _ => Subsingleton.elim _ _))

/-- The constant point as coefficients on `nonemptySets`.

Catalogue: qt-def-factorization-homology. -/
abbrev pointCoefficients : nonemptySets.FullSubcategory ⥤ TopCat.{0} :=
  (Functor.const _).obj (TopCat.of PUnit)

/-- `∫_∅` over `P = nonemptySets` with point coefficients is empty: `Disk_{/∅}` is empty, as no
nonempty subset lies in `∅`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem factorizationHomology_empty_isEmpty :
    IsEmpty (ObjectProperty.factorizationHomology nonemptySets pointCoefficients ∅) := by
  have hJ : IsEmpty (CostructuredArrow (ObjectProperty.ι nonemptySets) (∅ : Set Bool)) :=
    ⟨fun c => c.left.property (Set.subset_empty_iff.1 (leOfHom c.hom))⟩
  have f : ObjectProperty.factorizationHomology nonemptySets pointCoefficients ∅ ⟶
      TopCat.of PEmpty := coend.desc (fun j => hJ.elim j) (by intro i; exact hJ.elim i)
  exact ⟨fun x => PEmpty.elim (f x)⟩

/-- The assumption that the declaration drops, negated at the same instance: `nonemptySets` is not
closed under closed covers: `∅` lies in its closure under pullback squares (through
`meetSquare`) but not in it, while a disk category of Definition 2.29 is so closed.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.29, p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem nonemptySets_not_closed :
    ObjectProperty.closedCoverClosure (fun _ => True) nonemptySets ∅ ∧ ¬ nonemptySets ∅ := by
  have hF : nonemptySets ({false} : Set Bool) := Set.singleton_ne_empty _
  have hT : nonemptySets ({true} : Set Bool) := Set.singleton_ne_empty _
  have hU : nonemptySets (Set.univ : Set Bool) := Set.univ_nonempty.ne_empty
  exact ⟨.cover meetSquare trivial meetSquare_isPullback (.of hF) (.of hT) (.of hU),
    fun h => h rfl⟩

/-- For contrast: over the closure `P'` of `nonemptySets` under pullback squares
(a class closed under closed covers, as a disk category is: not checked), `∅` is a disk and `∫_∅`
with point coefficients is nonempty: the point on the summand of `id_∅`.
See more: Ayala–Francis, The cobordism hypothesis, Definition 2.31, p. 15.
Catalogue: qt-def-factorization-homology. -/
theorem closure_factorizationHomology_empty_nonempty :
    Nonempty (ObjectProperty.factorizationHomology
      (ObjectProperty.closedCoverClosure (fun _ => True) nonemptySets)
      ((Functor.const _).obj (TopCat.of PUnit)) ∅) := by
  let P : ObjectProperty (Set Bool) :=
    ObjectProperty.closedCoverClosure (fun _ => True) nonemptySets
  let X : P.FullSubcategory := ⟨∅, nonemptySets_not_closed.1⟩
  let F : P.FullSubcategory ⥤ TopCat.{0} := (Functor.const _).obj (TopCat.of PUnit)
  let j : CostructuredArrow P.ι X.obj := CostructuredArrow.mk (Y := X) (𝟙 X.obj)
  let v : (nerve (Under j)ᵒᵖ) _⦋0⦌ := ComposableArrows.mk₀ (op (Under.mk (𝟙 j)))
  let w : SSet.toTop.obj (SSet.uliftFunctor.{0, 0}.obj (nerve (Under j)ᵒᵖ)) :=
    (SSet.toTop.map ((SSet.yonedaEquiv (n := ⦋0⦌)).symm (ULift.up v))).hom
      ((SSet.toTopSimplex.{0}.inv.app ⦋0⦌).hom default)
  let G := ((Under.mapFunctor (CostructuredArrow P.ι X.obj) ⋙ Cat.opFunctor ⋙
    nerveFunctor.{0, 0}) ⋙ (SSet.uliftFunctor.{0, 0} ⋙ SSet.toTop.{0})) ⋙
      (curriedTensor TopCat).flip ⋙
        (Functor.whiskeringLeft _ _ _).obj (CostructuredArrow.proj P.ι X.obj ⋙ F)
  exact ⟨(coend.ι G j).hom ((PUnit.unit : PUnit), w)⟩

end FactorizationHomologyWidening
