import Canon.CobordismLurie.EquivariantZigzag
import Canon.CobordismLurie.Equivariant.Sanity
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.Lemmas.CobordismGeneral.GeneralLinear.ClassifyingOrbits
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.HigherCat.WeakEquivalence
import Mathlib.Algebra.Module.PUnit
import Mathlib.Data.Fintype.Card

/-!
# Tests for zigzags of equivariant weak equivalences of Kan complexes

Zigzags join only Kan complexes, can be reversed and joined, and keep the components. Out of a
free source each of their arrows induces a weak equivalence; out of a point the projection of a
universal space to a point does not.
-/

namespace CobordismLurie.EquivariantZigzagSanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

open homotopyFixedPoints (universalSpace)

universe u

variable {G : SSet.{u}} [GrpObj G]

/-- The first end of a zigzag is a Kan complex. -/
theorem left_kan {A B : Mod SSet.{u} G} (z : EquivariantZigzag G A B) : SSet.KanComplex A.X := by
  cases z <;> assumption

/-- The second end of a zigzag is a Kan complex. -/
theorem right_kan {A B : Mod SSet.{u} G} (z : EquivariantZigzag G A B) : SSet.KanComplex B.X := by
  induction z <;> assumption

/-- Zigzags that meet can be joined. -/
theorem joined {A B C : Mod SSet.{u} G} (z : EquivariantZigzag G A B)
    (z' : EquivariantZigzag G B C) : Nonempty (EquivariantZigzag G A C) := by
  induction z with
  | refl A hA => exact ⟨z'⟩
  | forward hA f hf _ ih => exact ⟨.forward hA f hf (ih z').some⟩
  | backward hA f hf _ ih => exact ⟨.backward hA f hf (ih z').some⟩

/-- A zigzag can be walked from the other end. -/
theorem reversed {A B : Mod SSet.{u} G} (z : EquivariantZigzag G A B) :
    Nonempty (EquivariantZigzag G B A) := by
  induction z with
  | refl A hA => exact ⟨.refl A hA⟩
  | forward hA f hf z ih => exact joined ih.some (.backward (left_kan z) f hf (.refl _ hA))
  | backward hA f hf z ih => exact joined ih.some (.forward (left_kan z) f hf (.refl _ hA))

/-- The ends of a zigzag have the same components. -/
theorem components {A B : Mod SSet.{u} G} (z : EquivariantZigzag G A B) :
    Nonempty (SSet.π₀ A.X ≃ SSet.π₀ B.X) := by
  induction z with
  | refl A hA => exact ⟨Equiv.refl _⟩
  | forward hA f hf _ ih =>
    exact ⟨(Equiv.ofBijective _
      (bijective_mapπ₀_of_bijective_precomp fun S => hf (discrete.obj S))).trans ih.some⟩
  | backward hA f hf _ ih =>
    exact ⟨(Equiv.ofBijective _
      (bijective_mapπ₀_of_bijective_precomp fun S => hf (discrete.obj S))).symm.trans ih.some⟩

/-- Forgetting the action, a zigzag is a zigzag of weak equivalences of one-object diagrams. -/
theorem forget_action {A B : Mod SSet.{u} G} (z : EquivariantZigzag G A B) :
    CobordismProgram.AreWeaklyEquivalent ((Functor.const (Discrete PUnit.{1})).obj A.X)
      ((Functor.const (Discrete PUnit.{1})).obj B.X) := by
  induction z with
  | refl A hA => exact Relation.EqvGen.refl _
  | forward hA f hf _ ih =>
    exact (Relation.EqvGen.rel _ _
      ⟨(Functor.const (Discrete PUnit.{1})).map f.hom, fun _ => hf⟩).trans _ _ _ ih
  | backward hA f hf _ ih =>
    exact ((Relation.EqvGen.rel _ _
      ⟨(Functor.const (Discrete PUnit.{1})).map f.hom, fun _ => hf⟩).symm _ _).trans _ _ _ ih

/-- No zigzag joins two points that a transposition exchanges to a single point. -/
theorem no_zigzag_bool_point :
    IsEmpty (EquivariantZigzag (discreteSSet (Equiv.Perm Bool)) { X := discreteSSet Bool }
      { X := discreteSSet PUnit.{1} }) := by
  refine ⟨fun z => ?_⟩
  obtain ⟨e⟩ := components z
  exact absurd (Fintype.card_congr ((π₀DiscreteEquiv Bool).symm.trans
    (e.trans (π₀DiscreteEquiv PUnit.{1})))) (by decide)

/-- Out of a free source every arrow of every zigzag induces a weak equivalence. -/
theorem induces_of_free (P : SSet.{u}) [ModObj G P] (hP : IsLevelwiseFree G P)
    {A B : Mod SSet.{u} G} (z : EquivariantZigzag G A B) : z.InducesWeakEquivalences P := by
  induction z with
  | refl A hA => trivial
  | forward hA f hf z ih =>
    have := hA
    have := left_kan z
    exact ⟨CobordismLow.isWeakEquivalence_equivariantPostcomp hP f.hom hf, ih⟩
  | backward hA f hf z ih =>
    have := hA
    have := left_kan z
    exact ⟨CobordismLow.isWeakEquivalence_equivariantPostcomp hP f.hom hf, ih⟩

/-- When all induced maps are weak equivalences, the simplicial sets of equivariant maps at the
two ends are weakly equivalent, not merely alike on components. -/
theorem ends_weakly_equivalent (P : SSet.{u}) [ModObj G P] {A B : Mod SSet.{u} G}
    (z : EquivariantZigzag G A B) (h : z.InducesWeakEquivalences P) :
    CobordismProgram.AreWeaklyEquivalent
      ((Functor.const (Discrete PUnit.{1})).obj (equivariantHom G P A.X).toSSet)
      ((Functor.const (Discrete PUnit.{1})).obj (equivariantHom G P B.X).toSSet) := by
  induction z with
  | refl A hA => exact Relation.EqvGen.refl _
  | forward hA f hf _ ih =>
    exact (Relation.EqvGen.rel _ _ ⟨(Functor.const (Discrete PUnit.{1})).map
      (equivariantPostcompose (G := G) P f.hom), fun _ => h.1⟩).trans _ _ _ (ih h.2)
  | backward hA f hf _ ih =>
    exact ((Relation.EqvGen.rel _ _ ⟨(Functor.const (Discrete PUnit.{1})).map
      (equivariantPostcompose (G := G) P f.hom), fun _ => h.1⟩).symm _ _).trans _ _ _ (ih h.2)

/-- The projection of the universal space of the permutations of the booleans to a point is an
equivariant weak equivalence of Kan complexes. -/
theorem universal_to_point :
    ∃ (_ : SSet.KanComplex (universalSpace (discreteSSet (Equiv.Perm Bool))))
      (v : universalSpace (discreteSSet (Equiv.Perm Bool)) ⟶ discreteSSet PUnit.{1})
      (_ : IsModHom (discreteSSet (Equiv.Perm Bool)) v), IsWeakEquivalence v := by
  let Γ : SSet.{0} := discreteSSet (Equiv.Perm Bool)
  let E : SSet.{0} := universalSpace Γ
  let v : E ⟶ discreteSSet PUnit.{1} :=
    { app := fun n => ↾fun _ => discreteSSet.ofPoint n PUnit.unit }
  have : IsIso (toUnit (discreteSSet PUnit.{1})) :=
    ⟨⟨{ app := fun n => ↾fun _ => discreteSSet.ofPoint n PUnit.unit }, rfl, toUnit_unique _ _⟩⟩
  refine ⟨CobordismGeneral.kanComplex_universalSpace Γ, v,
    (isModHom_iff_smulApp Γ E (discreteSSet PUnit.{1}) v).2 fun _ _ _ => rfl,
    (isWeakEquivalence_of_isIso (toUnit (discreteSSet PUnit.{1}))).of_comp_right ?_⟩
  exact toUnit_unique (v ≫ toUnit (discreteSSet PUnit.{1})) (toUnit E) ▸
    isWeakEquivalence_toUnit_universalSpace Γ

/-- The universal space of the permutations of the booleans is joined to a point in both
directions, by an arrow that is no isomorphism: the two differ already on vertices. -/
theorem universal_joined_to_point :
    Nonempty (EquivariantZigzag (discreteSSet (Equiv.Perm Bool))
      { X := universalSpace (discreteSSet (Equiv.Perm Bool)) }
      { X := discreteSSet PUnit.{1} }) ∧
    Nonempty (EquivariantZigzag (discreteSSet (Equiv.Perm Bool))
      { X := discreteSSet PUnit.{1} }
      { X := universalSpace (discreteSSet (Equiv.Perm Bool)) }) ∧
    IsEmpty (universalSpace (discreteSSet (Equiv.Perm Bool)) ≅ discreteSSet PUnit.{1}) := by
  obtain ⟨hE, v, hm, hv⟩ := universal_to_point
  refine ⟨⟨.forward (A := { X := universalSpace (discreteSSet (Equiv.Perm Bool)) })
      (A' := { X := discreteSSet PUnit.{1} }) hE ⟨v⟩ hv
      (.refl _ (discreteSSet.instKanComplex PUnit.{1}))⟩,
    ⟨.backward (A := { X := discreteSSet PUnit.{1} })
      (A' := { X := universalSpace (discreteSSet (Equiv.Perm Bool)) })
      (discreteSSet.instKanComplex PUnit.{1}) ⟨v⟩ hv (.refl _ hE)⟩, ⟨fun e => ?_⟩⟩
  have h : Function.Injective (e.hom.app (op ⦋0⦌)) := (e.app (op ⦋0⦌)).toEquiv.injective
  have h1 := @h (fun _ => discreteSSet.ofPoint _ 1)
    (fun _ => discreteSSet.ofPoint _ (Equiv.swap true false)) rfl
  exact absurd (congrArg (fun γ : Equiv.Perm Bool => γ true)
    (congrArg discreteSSet.toPoint (congrFun h1 0))) (by decide)

/-- Out of a point, the arrow from the universal space to a point does not induce a weak
equivalence: not alone in either direction, and not as the first or the second of two arrows. -/
theorem not_induces_point :
    ∃ (hE : SSet.KanComplex (universalSpace (discreteSSet (Equiv.Perm Bool))))
      (v : universalSpace (discreteSSet (Equiv.Perm Bool)) ⟶ discreteSSet PUnit.{1})
      (_ : IsModHom (discreteSSet (Equiv.Perm Bool)) v) (hv : IsWeakEquivalence v)
      (hi : IsWeakEquivalence (𝟙 (universalSpace (discreteSSet (Equiv.Perm Bool))))),
    ¬ (EquivariantZigzag.forward (G := discreteSSet (Equiv.Perm Bool))
        (A := { X := universalSpace (discreteSSet (Equiv.Perm Bool)) })
        (A' := { X := discreteSSet PUnit.{1} }) hE ⟨v⟩ hv
        (.refl _ (discreteSSet.instKanComplex PUnit.{1}))).InducesWeakEquivalences
          (discreteSSet PUnit.{1}) ∧
      ¬ (EquivariantZigzag.backward (G := discreteSSet (Equiv.Perm Bool))
        (A := { X := discreteSSet PUnit.{1} })
        (A' := { X := universalSpace (discreteSSet (Equiv.Perm Bool)) })
        (discreteSSet.instKanComplex PUnit.{1}) ⟨v⟩ hv
        (.refl _ hE)).InducesWeakEquivalences (discreteSSet PUnit.{1}) ∧
      ¬ (EquivariantZigzag.forward (G := discreteSSet (Equiv.Perm Bool))
        (A := { X := universalSpace (discreteSSet (Equiv.Perm Bool)) })
        (A' := { X := universalSpace (discreteSSet (Equiv.Perm Bool)) }) hE ⟨𝟙 _⟩ hi
        (.forward (A := { X := universalSpace (discreteSSet (Equiv.Perm Bool)) })
          (A' := { X := discreteSSet PUnit.{1} }) hE ⟨v⟩ hv
          (.refl _ (discreteSSet.instKanComplex PUnit.{1})))).InducesWeakEquivalences
            (discreteSSet PUnit.{1}) := by
  obtain ⟨hE, v, hm, hv⟩ := universal_to_point
  have key : ¬ IsWeakEquivalence
      (equivariantPostcompose (G := discreteSSet (Equiv.Perm Bool)) (discreteSSet PUnit.{1}) v) :=
    EquivariantSanity.not_isWeakEquivalence_of_isEmpty _
      EquivariantSanity.no_fixed_point_universalSpace
      ⟨Functor.HomObj.ofNatTrans (𝟙 _), fun _ _ _ _ => rfl⟩
  exact ⟨hE, v, hm, hv, isWeakEquivalence_of_isIso _,
    fun h => key h.1, fun h => key h.1, fun h => key h.2.1⟩

end CobordismLurie.EquivariantZigzagSanity
