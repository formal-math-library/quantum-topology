import Canon.FusionFieldTheory.Proofs.LaxCoslice.SquareComponents
import Canon.Lemmas.HigherCat.HoPullbackEnds
import Canon.Lemmas.HigherCat.Suspension
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Canon.PrTensor.Presentation.Proofs.Model4.Small.Model
import Canon.TensorCat.TC.Presentation.Proofs.Equivalence

/-!
# Levelwise weak equivalences descend to smaller universes

Diagrams of Kan complexes whose lifts to a larger universe are joined by a zigzag of levelwise weak
equivalences are so joined in the smaller universe: the homotopy fibre product of the zigzag has
small classes of cells, so it contains a small diagram with a levelwise weak equivalence to it.

## Main results

* `ComparisonTheorems.TCPresentation.exists_span_of_eqvGen`: zigzags of levelwise weak equivalences of
  diagrams of Kan complexes are spans.
* `ComparisonTheorems.TCPresentation.exists_span_of_ulift`: they descend to smaller universes.
* `ComparisonTheorems.TCPresentation.exists_gammaSpan_of_cospan`: so do two levelwise weak equivalences to
  one functor on Segal's category, with their values on path components.
-/

namespace ComparisonTheorems.TCPresentation

open CategoryTheory Simplicial Opposite HigherCat
open BraidedDualizability.BrTensModel

universe w v

section Diagrams

variable {J : Type} [SmallCategory J]

/-- A levelwise weak equivalence between lifts to a larger universe is the lift of one. -/
theorem exists_of_ulift {D E : J ⥤ SSet.{w}}
    (f : D ⋙ SSet.uliftFunctor.{v} ⟶ E ⋙ SSet.uliftFunctor.{v})
    (hf : ∀ j, IsWeakEquivalence (f.app j)) :
    ∃ a : D ⟶ E, Functor.whiskerRight a SSet.uliftFunctor.{v} = f ∧
      ∀ j, IsWeakEquivalence (a.app j) := by
  obtain ⟨a, rfl⟩ := (SSet.Ulift.fullyFaithful.{v}.whiskeringRight J).map_surjective f
  refine ⟨a, rfl, fun j => ?_⟩
  rw [← SSet.Ulift.isWeakEquivalence_iff_higherCat, ← SSet.Ulift.isWeakEquivalence_map_iff.{v},
    SSet.Ulift.isWeakEquivalence_iff_higherCat]
  exact hf j

/-- A span of levelwise weak equivalences to lifts to a larger universe contains the lift of one. -/
theorem exists_ulift_of_span {D D' : J ⥤ SSet.{w}} {S : J ⥤ SSet.{max w v}}
    (hD : ∀ j, SSet.KanComplex (D.obj j)) (hS : ∀ j, SSet.KanComplex (S.obj j))
    (a : S ⟶ D ⋙ SSet.uliftFunctor.{v}) (b : S ⟶ D' ⋙ SSet.uliftFunctor.{v})
    (ha : ∀ j, IsWeakEquivalence (a.app j)) (hb : ∀ j, IsWeakEquivalence (b.app j)) :
    ∃ (E : J ⥤ SSet.{w}) (u : E ⋙ SSet.uliftFunctor.{v} ⟶ S) (a' : E ⟶ D) (b' : E ⟶ D'),
      (∀ j, SSet.KanComplex (E.obj j)) ∧ (∀ j, IsWeakEquivalence (a'.app j)) ∧
        (∀ j, IsWeakEquivalence (b'.app j)) ∧
          Functor.whiskerRight a' SSet.uliftFunctor.{v} = u ≫ a ∧
            Functor.whiskerRight b' SSet.uliftFunctor.{v} = u ≫ b := by
  have hsmall : ∀ j, Small.IsHoSmall.{w} (S.obj j) := fun j =>
    have : SSet.KanComplex ((D ⋙ SSet.uliftFunctor.{v}).obj j) :=
      (SSet.Ulift.kanComplex_iff.{v} (D.obj j)).2 (hD j)
    (Small.isHoSmall_congr (ha j)).2 (Small.isHoSmall_of_small fun n =>
      inferInstanceAs (_root_.Small.{w} (ULift.{v} _)))
  obtain ⟨K, hKs, -, hK, hι⟩ := Small.exists_hull hsmall (fun _ _ => ∅) fun _ _ =>
    inferInstanceAs (_root_.Small.{w} (∅ : Set _))
  obtain ⟨E, e, hE⟩ := Small.exists_shrink.{w, v} K.diagram fun j m => hKs j m
  have he : ∀ j, IsWeakEquivalence ((e.hom ≫ K.ι).app j) := fun j =>
    (isWeakEquivalence_of_isIso (e.hom.app j)).comp (hι j)
  obtain ⟨a', hea, ha'⟩ := exists_of_ulift ((e.hom ≫ K.ι) ≫ a) fun j => (he j).comp (ha j)
  obtain ⟨b', heb, hb'⟩ := exists_of_ulift ((e.hom ≫ K.ι) ≫ b) fun j => (he j).comp (hb j)
  exact ⟨E, e.hom ≫ K.ι, a', b', fun j => hE j (hK j), ha', hb', hea, heb⟩

/-- Spans of levelwise weak equivalences of diagrams of Kan complexes compose. -/
theorem exists_span_trans {X Y Z S T : J ⥤ SSet.{w}} (hY : ∀ j, SSet.KanComplex (Y.obj j))
    (hS : ∀ j, SSet.KanComplex (S.obj j)) (hT : ∀ j, SSet.KanComplex (T.obj j))
    (a : S ⟶ X) (b : S ⟶ Y) (c : T ⟶ Y) (d : T ⟶ Z) (ha : ∀ j, IsWeakEquivalence (a.app j))
    (hb : ∀ j, IsWeakEquivalence (b.app j)) (hc : ∀ j, IsWeakEquivalence (c.app j))
    (hd : ∀ j, IsWeakEquivalence (d.app j)) :
    ∃ (E : J ⥤ SSet.{w}) (a : E ⟶ X) (b : E ⟶ Z), (∀ j, SSet.KanComplex (E.obj j)) ∧
      (∀ j, IsWeakEquivalence (a.app j)) ∧ ∀ j, IsWeakEquivalence (b.app j) := by
  refine ⟨hoPullbackFunctor b c, hoPullbackFunctor.fst b c ≫ a,
    { app := fun j => hoPullback.snd (b.app j) (c.app j)
      naturality := fun _ _ φ => hoPullback.map_snd _ _ _ (b.naturality φ).symm
        (c.naturality φ).symm } ≫ d, fun j => kanComplex_hoPullback _ _,
    fun j => ?_, fun j => ?_⟩
  · exact (FusionFieldTheory.isWeakEquivalence_hoPullback_fst_of_right _ (hc j)).comp (ha j)
  · exact (FusionFieldTheory.isWeakEquivalence_hoPullback_snd_of_left _ (hb j)).comp (hd j)

/-- Diagrams of Kan complexes joined by a zigzag of levelwise weak equivalences are the ends of
a span of such. -/
theorem exists_span_of_eqvGen {D D' : J ⥤ SSet.{w}}
    (h : Relation.EqvGen (fun X Y : J ⥤ SSet.{w} => ∃ f : X ⟶ Y, ∀ j, IsWeakEquivalence (f.app j))
      D D') (hD : ∀ j, SSet.KanComplex (D.obj j)) (hD' : ∀ j, SSet.KanComplex (D'.obj j)) :
    ∃ (E : J ⥤ SSet.{w}) (a : E ⟶ D) (b : E ⟶ D'), (∀ j, SSet.KanComplex (E.obj j)) ∧
      (∀ j, IsWeakEquivalence (a.app j)) ∧ ∀ j, IsWeakEquivalence (b.app j) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{w}
  have key : ∃ (E : J ⥤ SSet.{w}) (a : E ⟶ D ⋙ R) (b : E ⟶ D' ⋙ R),
      (∀ j, SSet.KanComplex (E.obj j)) ∧
      (∀ j, IsWeakEquivalence (a.app j)) ∧ ∀ j, IsWeakEquivalence (b.app j) := by
    clear hD hD'
    induction h with
    | rel X Y h =>
      obtain ⟨f, hf⟩ := h
      refine ⟨X ⋙ R, 𝟙 _, Functor.whiskerRight f R, fun j => hR _, fun j => isWeakEquivalence_id _,
        fun j => (hη (X.obj j)).of_comp_left ?_⟩
      have := η.naturality (f.app j)
      exact (congrArg IsWeakEquivalence this).mp ((hf j).comp (hη _))
    | refl X =>
      exact ⟨X ⋙ R, 𝟙 _, 𝟙 _, fun j => hR _, fun j => isWeakEquivalence_id _,
        fun j => isWeakEquivalence_id _⟩
    | symm X Y _ ih =>
      obtain ⟨E, a, b, hE, ha, hb⟩ := ih
      exact ⟨E, b, a, hE, hb, ha⟩
    | trans X Y Z _ _ ih ih' =>
      obtain ⟨E, a, b, hE, ha, hb⟩ := ih
      obtain ⟨E', a', b', hE', ha', hb'⟩ := ih'
      exact exists_span_trans (fun j => hR _) hE hE' a b a' b' ha hb ha' hb'
  obtain ⟨E, a, b, hE, ha, hb⟩ := key
  obtain ⟨E, a, b, hE, ha, hb⟩ := exists_span_trans (fun j => hR _) hD hE (𝟙 D)
    (Functor.whiskerLeft D η) a b (fun j => isWeakEquivalence_id _) (fun j => hη _) ha hb
  exact exists_span_trans (fun j => hR _) hE hD' a b (Functor.whiskerLeft D' η) (𝟙 D') ha hb
    (fun j => hη _) (fun j => isWeakEquivalence_id _)

/-- Diagrams of Kan complexes whose lifts to a larger universe are joined by a zigzag of levelwise
weak equivalences are the ends of a span of such in the smaller universe. -/
theorem exists_span_of_ulift {D D' : J ⥤ SSet.{w}} (hD : ∀ j, SSet.KanComplex (D.obj j))
    (hD' : ∀ j, SSet.KanComplex (D'.obj j))
    (h : Relation.EqvGen
      (fun X Y : J ⥤ SSet.{max w v} => ∃ f : X ⟶ Y, ∀ j, IsWeakEquivalence (f.app j))
      (D ⋙ SSet.uliftFunctor.{v}) (D' ⋙ SSet.uliftFunctor.{v})) :
    ∃ (E : J ⥤ SSet.{w}) (a : E ⟶ D) (b : E ⟶ D'), (∀ j, SSet.KanComplex (E.obj j)) ∧
      (∀ j, IsWeakEquivalence (a.app j)) ∧ ∀ j, IsWeakEquivalence (b.app j) := by
  obtain ⟨S, a, b, hS, ha, hb⟩ := exists_span_of_eqvGen h
    (fun j => (SSet.Ulift.kanComplex_iff.{v} (D.obj j)).2 (hD j))
    fun j => (SSet.Ulift.kanComplex_iff.{v} (D'.obj j)).2 (hD' j)
  obtain ⟨E, -, a, b, hE, ha, hb, -⟩ := exists_ulift_of_span.{w, v} hD hS a b ha hb
  exact ⟨E, a, b, hE, ha, hb⟩

/-- Diagrams of Kan complexes whose lifts to a larger universe have levelwise weak equivalences to
one diagram are the ends of a span of such, which commutes with them on path components. -/
theorem exists_span_of_cospan {D D' : J ⥤ SSet.{w}} {U : J ⥤ SSet.{max w v}}
    (hD : ∀ j, SSet.KanComplex (D.obj j)) (hD' : ∀ j, SSet.KanComplex (D'.obj j))
    (hU : ∀ j, SSet.KanComplex (U.obj j)) (f : D ⋙ SSet.uliftFunctor.{v} ⟶ U)
    (g : D' ⋙ SSet.uliftFunctor.{v} ⟶ U) (hf : ∀ j, IsWeakEquivalence (f.app j))
    (hg : ∀ j, IsWeakEquivalence (g.app j)) :
    ∃ (E : J ⥤ SSet.{w}) (a : E ⟶ D) (b : E ⟶ D'), (∀ j, SSet.KanComplex (E.obj j)) ∧
      (∀ j, IsWeakEquivalence (a.app j)) ∧ (∀ j, IsWeakEquivalence (b.app j)) ∧
        ∀ j (x : (E.obj j) _⦋0⦌),
          SSet.π₀.mk ((f.app j).app (op ⦋0⦌) (ULift.up ((a.app j).app (op ⦋0⦌) x))) =
            SSet.π₀.mk ((g.app j).app (op ⦋0⦌) (ULift.up ((b.app j).app (op ⦋0⦌) x))) := by
  have kD (j) : SSet.KanComplex ((D ⋙ SSet.uliftFunctor.{v}).obj j) :=
    (SSet.Ulift.kanComplex_iff.{v} (D.obj j)).2 (hD j)
  have kD' (j) : SSet.KanComplex ((D' ⋙ SSet.uliftFunctor.{v}).obj j) :=
    (SSet.Ulift.kanComplex_iff.{v} (D'.obj j)).2 (hD' j)
  let s : hoPullbackFunctor f g ⟶ D' ⋙ SSet.uliftFunctor.{v} :=
    { app := fun j => hoPullback.snd (f.app j) (g.app j)
      naturality := fun _ _ φ => hoPullback.map_snd _ _ _ (f.naturality φ).symm
        (g.naturality φ).symm }
  obtain ⟨E, u, a, b, hE, ha, hb, hua, hub⟩ := exists_ulift_of_span.{w, v} hD
    (fun j => kanComplex_hoPullback _ _) (hoPullbackFunctor.fst f g) s
    (fun j => FusionFieldTheory.isWeakEquivalence_hoPullback_fst_of_right _ (hg j))
    fun j => FusionFieldTheory.isWeakEquivalence_hoPullback_snd_of_left _ (hf j)
  refine ⟨E, a, b, hE, ha, hb, fun j x => ?_⟩
  have h := π₀_mk_app_fst_eq (f.app j) (g.app j) ((u.app j).app (op ⦋0⦌) (ULift.up x))
  rwa [show (hoPullback.fst (f.app j) (g.app j)).app _ ((u.app j).app (op ⦋0⦌) (ULift.up x)) =
      ULift.up ((a.app j).app (op ⦋0⦌) x) from
        congrArg (fun t => (t.app j).app (op ⦋0⦌) (ULift.up x)) hua.symm,
    show (hoPullback.snd (f.app j) (g.app j)).app _ ((u.app j).app (op ⦋0⦌) (ULift.up x)) =
      ULift.up ((b.app j).app (op ⦋0⦌) x) from
        congrArg (fun t => (t.app j).app (op ⦋0⦌) (ULift.up x)) hub.symm] at h

end Diagrams

section Functors

variable {n : ℕ}

/-- A zigzag of levelwise weak equivalences of functors from Segal's category to spaces is one of
diagrams. -/
theorem eqvGen_uncurry {X Y : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (h : Relation.EqvGen (fun X Y : SegalGamma ⥤ NUpleSimplicialSpace.{w} n =>
      ∃ f : X ⟶ Y, ∀ m K, IsWeakEquivalence ((f.app m).app K)) X Y) :
    Relation.EqvGen (fun D D' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{w} =>
      ∃ f : D ⟶ D', ∀ j, IsWeakEquivalence (f.app j))
      (Functor.uncurry.obj X) (Functor.uncurry.obj Y) := by
  induction h with
  | rel X Y h =>
    obtain ⟨f, hf⟩ := h
    exact .rel _ _ ⟨Functor.uncurry.map f, fun j => hf j.1 j.2⟩
  | refl X => exact .refl _
  | symm X Y _ ih => exact .symm _ _ ih
  | trans X Y Z _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Functors from Segal's category to spaces with Kan levels whose lifts to a larger universe have
levelwise weak equivalences to one functor are the ends of a span of such, which commutes with them
on path components. -/
theorem exists_gammaSpan_of_cospan {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    {U : SegalGamma ⥤ NUpleSimplicialSpace.{max w v} n}
    (kA : ∀ m K, SSet.KanComplex ((A.obj m).obj K))
    (kA' : ∀ m K, SSet.KanComplex ((A'.obj m).obj K))
    (kU : ∀ m K, SSet.KanComplex ((U.obj m).obj K))
    (f : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v} ⟶ U)
    (g : A' ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v} ⟶ U)
    (hf : ∀ m K, IsWeakEquivalence ((f.app m).app K))
    (hg : ∀ m K, IsWeakEquivalence ((g.app m).app K)) :
    ∃ (E : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (a : E ⟶ A) (b : E ⟶ A'),
      (∀ m K, SSet.KanComplex ((E.obj m).obj K)) ∧
        (∀ m K, IsWeakEquivalence ((a.app m).app K)) ∧
          (∀ m K, IsWeakEquivalence ((b.app m).app K)) ∧ ∀ m K (x : ((E.obj m).obj K) _⦋0⦌),
            SSet.π₀.mk (((f.app m).app K).app (op ⦋0⦌)
                (ULift.up (((a.app m).app K).app (op ⦋0⦌) x))) =
              SSet.π₀.mk (((g.app m).app K).app (op ⦋0⦌)
                (ULift.up (((b.app m).app K).app (op ⦋0⦌) x))) := by
  let i (A : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) :
      Functor.uncurry.obj A ⋙ SSet.uliftFunctor.{v} ⟶ Functor.uncurry.obj
        (A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{v}) := { app := fun j => 𝟙 _ }
  obtain ⟨E, a, b, hE, ha, hb, h⟩ := exists_span_of_cospan.{w, v} (D := Functor.uncurry.obj A)
    (D' := Functor.uncurry.obj A') (fun j => kA j.1 j.2) (fun j => kA' j.1 j.2)
    (fun j => kU j.1 j.2) (i A ≫ Functor.uncurry.map f) (i A' ≫ Functor.uncurry.map g)
    (fun j => hf j.1 j.2) fun j => hg j.1 j.2
  exact ⟨Functor.curry.obj E, Functor.curry.map a ≫ (Functor.currying.unitIso.app A).inv,
    Functor.curry.map b ≫ (Functor.currying.unitIso.app A').inv, fun m K => hE (m, K),
    fun m K => (ha (m, K)).comp (isWeakEquivalence_of_isIso _),
    fun m K => (hb (m, K)).comp (isWeakEquivalence_of_isIso _), fun m K x => h (m, K) x⟩

end Functors

end ComparisonTheorems.TCPresentation
