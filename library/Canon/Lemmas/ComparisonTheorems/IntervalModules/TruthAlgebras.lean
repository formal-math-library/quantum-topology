import Canon.FactorizationHomology.IntervalAlgebra.ModulePairs
import Canon.Lemmas.ComparisonTheorems.IntervalModules.TruthTriples
import Canon.Lemmas.FactorizationHomology.AssocRL.Inert
import Canon.Lemmas.FactorizationHomology.AssocRL.InertFamilies

/-!
# Truth values as algebras over `AssocRL`

In the symmetric monoidal ∞-category of truth values, with the disjunction as tensor product, three
propositions `M`, `A`, `N` give an algebra over `AssocRL`, an algebra with a module at each side.

## Main definitions and results

* `ComparisonTheorems.IntervalModules.truthAlgebra`: the algebra over `AssocRL`.
* `ComparisonTheorems.IntervalModules.areNaturallyEquivalentOver_truthAlgebra_iff`: it agrees with a
  functor of truth values on the families of intervals exactly when the values agree.
-/

open CategoryTheory SSet Simplicial Opposite Set InfinityCat FactorizationHomology
open FactorizationHomology.IntervalOp PropFam ComparisonTheorems.IntervalAlgebra AssocRL

namespace ComparisonTheorems.IntervalModules

/-- The truth value of a colour for the triple `M`, `A`, `N`. -/
def colourValue (M A N : Prop) (c : Colour) : Prop :=
  M ∧ c = .L ∨ A ∨ N ∧ c = .R

/-- The functor that sends a coloured set to the family of the truth values of its elements. -/
def colourFunctor (M A N : Prop) : Operators.{1} ⥤ PropFam.{1} where
  obj X := PropFam.of fun i => colourValue M A N (X.colour i)
  map {X Y} f := ⟨f.map, fun i j hij hi => by
    rcases (f.isMultimorphism j i (f.mem_fibre.2 hij)).1 with h | h
    · refine .inr (.inl ?_)
      rcases hi with hi | hi | hi
      exacts [(nomatch h.symm.trans hi.2), hi, (nomatch h.symm.trans hi.2)]
    · exact (congrArg (colourValue M A N) h).mp hi⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The algebra `A` with the modules `M` and `N` in truth values, as an algebra over `AssocRL`. -/
def truthAlgebra (M A N : Prop) : assocRL.{1}.1 ⟶ nerve PropFam.{1} :=
  nerveMap (colourFunctor M A N)

theorem isOperadMap_truthAlgebra (M A N : Prop) :
    IsOperadMap assocRL.2 proj.{1} (truthAlgebra M A N) := by
  refine ⟨rfl, fun e he => ?_⟩
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  have hf := (isInertEdgeOver_assocRL_iff f).1 he
  refine ⟨he.1, (congrArg (IsCoCartesianEdge proj.{1})
    (nerveMap_app_mk₁ (colourFunctor M A N) f)).mpr ?_⟩
  refine isCoCartesianEdge_of_forall_mem _ fun j hj => ?_
  obtain ⟨i, hi, -⟩ := hf.1 j
  exact ⟨i, hi, (congrArg (colourValue M A N) (hf.2 i j hi)).mpr hj⟩

/-- On the families of intervals the algebra agrees with the functor of a property exactly when the
property has, for every interval, the truth value of its colour. -/
theorem areNaturallyEquivalentOver_truthAlgebra_iff {J : Set ℝ} {M A N : Prop} {φ : Set ℝ → Prop}
    {hφ : ∀ ⦃U V : Set ℝ⦄, U ⊆ V → φ U → φ V} :
    AreNaturallyEquivalentOver proj.{1} (nerveMap (IntervalFam.toOperators J) ≫ truthAlgebra M A N)
      (IntervalFam.discs J ≫ ofPred φ hφ) ↔
        ∀ I, IsBasic J I → (colourValue M A N (IntervalFam.colour J I) ↔ φ I) := by
  refine (areNaturallyEquivalentOver_nerveMap_iff (P := index)
    (F := IntervalFam.toOperators J ⋙ colourFunctor M A N)
    (G := IntervalFam.toFam J ⋙ Fam.predFunctor φ hφ)).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨e, he⟩ I hI
    let X : IntervalFam.{0} J := ULift.up ⟨1, fun _ => ⟨I, hI⟩⟩
    obtain ⟨h₁, hm⟩ := he X
    have h₂ : (e.hom.app X).1 (0 : Fin 1) = some (0 : Fin 1) :=
      (congrFun hm (0 : Fin 1)).trans (FinPtd.eqToHom_apply h₁ (0 : Fin 1))
    have h₃ : (e.inv.app X).1 (0 : Fin 1) = some (0 : Fin 1) :=
      (congrArg (fun o : Option (Fin 1) => o.bind (e.inv.app X).1) h₂).symm.trans
        (congrArg (fun k => k.1 (0 : Fin 1)) (e.hom_inv_id_app X))
    exact ⟨(e.hom.app X).2 (0 : Fin 1) (0 : Fin 1) h₂, (e.inv.app X).2 (0 : Fin 1) (0 : Fin 1) h₃⟩
  · have h' (X : IntervalFam.{0} J) i := h _ (X.down.2 i).2
    exact ⟨NatIso.ofComponents (fun X =>
      { hom := ⟨some, fun i j hij hi => Option.some.inj hij ▸ (h' X i).1 hi⟩
        inv := ⟨some, fun i j hij hi => Option.some.inj hij ▸ (h' X i).2 hi⟩
        hom_inv_id := rfl
        inv_hom_id := rfl }) fun f => Subtype.ext (funext fun i => Option.bind_fun_some _),
      fun X => ⟨rfl, rfl⟩⟩

end ComparisonTheorems.IntervalModules
