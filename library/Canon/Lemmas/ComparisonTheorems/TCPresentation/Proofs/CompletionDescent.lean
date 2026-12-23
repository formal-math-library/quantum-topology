import Canon.Bridge.Proofs.HigherCat.Completion.Transfer
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.UniverseDescent
import Canon.PrTensor.FramedFieldTheory.Proofs.Engine.UniverseSegal
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Descend.Cells

/-!
# Completions and larger universes

Completions, value by value, of weakly equivalent functors from Segal's category to iterated Segal
spaces are weakly equivalent, and a functor to spaces that is weakly equivalent to the lift of one
of a smaller universe receives a levelwise weak equivalence from such a lift.

## Main results

* `ComparisonTheorems.TCPresentation.eqvGen_of_isCompletion`: completions of weakly equivalent functors
  are weakly equivalent.
* `ComparisonTheorems.TCPresentation.exists_from_ulift`: the levelwise weak equivalence from a lift.
-/

namespace ComparisonTheorems.TCPresentation

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherCat.Bridge BraidedDualizability.BrTensModel BraidedDualizability.BrTensModel.Small

universe a b w v

section Universes

/-- The map of lifts of a family of functions between simplicial sets of different universes. -/
def uliftMap {X : SSet.{a}} {Y : SSet.{b}} (S : UHom X Y) :
    SSet.uliftFunctor.{b}.obj X ⟶ SSet.uliftFunctor.{a}.obj Y where
  app m := ↾fun x => ULift.up (S.app m x.down)
  naturality _ _ g := by
    ext x
    exact congrArg ULift.up (S.naturality g x.down)

/-- The map of lifts of a bijective family is an isomorphism. -/
theorem isIso_uliftMap {X : SSet.{a}} {Y : SSet.{b}} (S : UHom X Y)
    (hS : ∀ m, Function.Bijective (S.app m)) : IsIso (uliftMap S) := by
  have (m : SimplexCategoryᵒᵖ) : IsIso ((uliftMap S).app m) :=
    (isIso_iff_bijective _).2
      (Equiv.ulift.{a}.symm.bijective.comp ((hS m).comp Equiv.ulift.{b}.bijective))
  exact NatIso.isIso_of_isIso_app _

/-- A map in bijection with a weak equivalence of simplicial sets is a weak equivalence. -/
theorem isWeakEquivalence_of_uhom {X X' : SSet.{a}} {Y Y' : SSet.{b}} {S : UHom X Y}
    {T : UHom X' Y'} (hS : ∀ m, Function.Bijective (S.app m))
    (hT : ∀ m, Function.Bijective (T.app m)) {f : X ⟶ X'} {g : Y ⟶ Y'} (h : S.Commutes T f g)
    (hf : IsWeakEquivalence f) : IsWeakEquivalence g := by
  rw [← SSet.Ulift.isWeakEquivalence_iff_higherCat, ← SSet.Ulift.isWeakEquivalence_map_iff.{a},
    SSet.Ulift.isWeakEquivalence_iff_higherCat]
  rw [← SSet.Ulift.isWeakEquivalence_iff_higherCat, ← SSet.Ulift.isWeakEquivalence_map_iff.{b},
    SSet.Ulift.isWeakEquivalence_iff_higherCat] at hf
  have := isIso_uliftMap S hS
  have := isIso_uliftMap T hT
  have e : uliftMap S ≫ SSet.uliftFunctor.{a}.map g =
      SSet.uliftFunctor.{b}.map f ≫ uliftMap T := by
    ext m x
    exact congrArg ULift.up (h m x.down).symm
  refine (isWeakEquivalence_of_isIso (uliftMap S)).of_comp_left ?_
  rw [e]
  exact hf.comp (isWeakEquivalence_of_isIso _)

end Universes

section Gamma

variable {n : ℕ}

/-- Functors from Segal's category to spaces with Kan levels joined by a zigzag of levelwise weak
equivalences are the ends of a span of such. -/
theorem exists_gammaSpan_of_eqvGen {X Y : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (h : Relation.EqvGen (fun X Y : SegalGamma ⥤ NUpleSimplicialSpace.{w} n =>
      ∃ f : X ⟶ Y, ∀ m K, IsWeakEquivalence ((f.app m).app K)) X Y)
    (kX : ∀ m K, SSet.KanComplex ((X.obj m).obj K))
    (kY : ∀ m K, SSet.KanComplex ((Y.obj m).obj K)) :
    ∃ (E : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (a : E ⟶ X) (b : E ⟶ Y),
      (∀ m K, SSet.KanComplex ((E.obj m).obj K)) ∧
        (∀ m K, IsWeakEquivalence ((a.app m).app K)) ∧
          ∀ m K, IsWeakEquivalence ((b.app m).app K) := by
  obtain ⟨E, a, b, hE, ha, hb⟩ := exists_span_of_eqvGen (eqvGen_uncurry h)
    (fun j => kX j.1 j.2) fun j => kY j.1 j.2
  exact ⟨Functor.curry.obj E, Functor.curry.map a ≫ (Functor.currying.unitIso.app X).inv,
    Functor.curry.map b ≫ (Functor.currying.unitIso.app Y).inv, fun m K => hE (m, K),
    fun m K => (ha (m, K)).comp (isWeakEquivalence_of_isIso _),
    fun m K => (hb (m, K)).comp (isWeakEquivalence_of_isIso _)⟩

/-- Completions of functors from Segal's category joined by a zigzag of levelwise weak equivalences
are so joined. -/
theorem eqvGen_of_isCompletion {Z Z' T T' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (h : Relation.EqvGen (fun X Y : SegalGamma ⥤ NUpleSimplicialSpace.{w} n =>
      ∃ f : X ⟶ Y, ∀ m K, IsWeakEquivalence ((f.app m).app K)) Z Z')
    (kZ : ∀ m K, SSet.KanComplex ((Z.obj m).obj K))
    (kZ' : ∀ m K, SSet.KanComplex ((Z'.obj m).obj K)) (c : Z ⟶ T) (c' : Z' ⟶ T')
    (hc : ∀ m, IsCompletion (c.app m)) (hc' : ∀ m, IsCompletion (c'.app m)) :
    Relation.EqvGen (fun X Y : SegalGamma ⥤ NUpleSimplicialSpace.{w} n =>
      ∃ f : X ⟶ Y, ∀ m K, IsWeakEquivalence ((f.app m).app K)) T T' := by
  obtain ⟨E, a, b, hE, ha, hb⟩ := exists_gammaSpan_of_eqvGen h kZ kZ'
  refine (iff_of_isCompletion (H := fun X => Relation.EqvGen
    (fun X Y : SegalGamma ⥤ NUpleSimplicialSpace.{w} n =>
      ∃ f : X ⟶ Y, ∀ m K, IsWeakEquivalence ((f.app m).app K)) X T')
    (fun {X Y} f _ _ hf => ⟨fun h => .trans _ _ _ (.symm _ _ (.rel _ _ ⟨f, hf⟩)) h,
      fun h => .trans _ _ _ (.rel _ _ ⟨f, hf⟩) h⟩) a c b c' ha hc hb hc').2 (.refl _)

/-- A functor from Segal's category to spaces joined by a zigzag of levelwise weak equivalences to
the lift of one from a smaller universe has a levelwise weak equivalence from such a lift. -/
theorem exists_from_ulift {T : SegalGamma ⥤ NUpleSimplicialSpace.{max w v} n}
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (h : Relation.EqvGen (fun X Y : SegalGamma ⥤ NUpleSimplicialSpace.{max w v} n =>
        ∃ f : X ⟶ Y, ∀ m K, IsWeakEquivalence ((f.app m).app K)) T
      (C ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v}))
    (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K))
    (kC : ∀ m K, SSet.KanComplex ((C.obj m).obj K)) :
    ∃ (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
      (r : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v} ⟶ T),
      (∀ m K, SSet.KanComplex ((A.obj m).obj K)) ∧
        ∀ m K, IsWeakEquivalence ((r.app m).app K) := by
  have kC' : ∀ m K, SSet.KanComplex (SSet.uliftFunctor.{v}.obj ((C.obj m).obj K)) := fun m K =>
    (SSet.Ulift.kanComplex_iff.{v} _).2 (kC m K)
  obtain ⟨E, a, b, hE, ha, hb⟩ := exists_gammaSpan_of_eqvGen h kT kC'
  let D : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{max w v} := Functor.uncurry.obj E
  have kD : ∀ j, SSet.KanComplex (D.obj j) := fun j => hE j.1 j.2
  have hsmall : ∀ j, Small.IsHoSmall.{w} (D.obj j) := fun j => by
    have : SSet.KanComplex (((C ⋙ (Functor.whiskeringRight _ _ _).obj
      SSet.uliftFunctor.{v}).obj j.1).obj j.2) := kC' j.1 j.2
    have := hE j.1 j.2
    exact (Small.isHoSmall_congr (hb j.1 j.2)).2 (Small.isHoSmall_of_small fun n =>
      inferInstanceAs (_root_.Small.{w} (ULift.{v} _)))
  obtain ⟨K, hKs, -, hK, hι⟩ := Small.exists_hull hsmall (fun _ _ => ∅) fun _ _ =>
    inferInstanceAs (_root_.Small.{w} (∅ : Set _))
  obtain ⟨A, e, hA⟩ := Small.exists_shrink.{w, v} K.diagram fun j m => hKs j m
  let r : Functor.curry.obj A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v} ⟶
      Functor.curry.obj D := Functor.curry.map (e.hom ≫ K.ι)
  refine ⟨Functor.curry.obj A, r ≫ (Functor.currying.unitIso.app E).inv ≫ a,
    fun m K => hA (m, K) (hK (m, K)), fun m L => ?_⟩
  exact ((isWeakEquivalence_of_isIso (e.hom.app (m, L))).comp (hι (m, L))).comp
    ((isWeakEquivalence_of_isIso _).comp (ha m L))

end Gamma

end ComparisonTheorems.TCPresentation
