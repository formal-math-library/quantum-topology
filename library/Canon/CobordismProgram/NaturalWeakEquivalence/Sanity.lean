import Canon.CategoryTheory.Localization.Saturated
import Canon.CobordismProgram.NaturalWeakEquivalence
import Canon.HigherCat.WeakEquivalence.Sanity
import Canon.Lemmas.HigherCat.IntervalVertices
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Tests of natural weak equivalence of diagrams of spaces

* Naturally isomorphic diagrams, and the two ends of a natural weak equivalence in either
  direction, are weakly equivalent; the relation is transitive.
* Weakly equivalent diagrams have naturally isomorphic diagrams of path components.
* The arrows at the same place of two weakly equivalent diagrams are both weak equivalences or
  both not.
* Two arrows between the same two discrete spaces of two points, the identity and a constant map,
  are equivalent at each object and not weakly equivalent as diagrams: naturality matters.
* It is the weak equivalence of diagrams in a category with weak equivalences, for the weak
  homotopy equivalences.
* Two weakly equivalent diagrams need not be joined by a single natural weak equivalence: two
  points going to the ends of an interval and two points going to one point.
* A point and the nerve of a non-trivial group have the same components and are not weakly
  equivalent: more than components matters.
-/

namespace CobordismProgram

open CategoryTheory Simplicial Opposite

universe u v w

namespace NaturalWeakEquivalenceSanity

open HigherCat

variable {D : Type w} [Category.{v} D] {F G H : D ⥤ SSet.{u}}

/-- Naturally isomorphic diagrams are weakly equivalent. -/
theorem areWeaklyEquivalent_of_iso (e : F ≅ G) : AreWeaklyEquivalent F G :=
  .rel _ _ ⟨e.hom, fun x => isWeakEquivalence_of_isIso (e.hom.app x)⟩

/-- A span of natural weak equivalences makes its two feet weakly equivalent. -/
theorem areWeaklyEquivalent_of_span (a : H ⟶ F) (b : H ⟶ G)
    (ha : ∀ x, IsWeakEquivalence (a.app x)) (hb : ∀ x, IsWeakEquivalence (b.app x)) :
    AreWeaklyEquivalent F G :=
  .trans _ _ _ (.symm _ _ (.rel _ _ ⟨a, ha⟩)) (.rel _ _ ⟨b, hb⟩)

/-- A cospan of natural weak equivalences makes its two feet weakly equivalent. -/
theorem areWeaklyEquivalent_of_cospan (a : F ⟶ H) (b : G ⟶ H)
    (ha : ∀ x, IsWeakEquivalence (a.app x)) (hb : ∀ x, IsWeakEquivalence (b.app x)) :
    AreWeaklyEquivalent F G :=
  .trans _ _ _ (.rel _ _ ⟨a, ha⟩) (.symm _ _ (.rel _ _ ⟨b, hb⟩))

/-- Weakly equivalent diagrams have naturally isomorphic diagrams of path components. -/
theorem nonempty_π₀_iso (h : AreWeaklyEquivalent F G) :
    Nonempty (F ⋙ SSet.π₀Functor ≅ G ⋙ SSet.π₀Functor) := by
  induction h with
  | rel F G h =>
    obtain ⟨τ, hτ⟩ := h
    have : ∀ x, IsIso ((Functor.whiskerRight τ SSet.π₀Functor).app x) := fun x =>
      (isIso_iff_bijective _).2 (bijective_mapπ₀_of_isWeakEquivalence (hτ x))
    have : IsIso (Functor.whiskerRight τ SSet.π₀Functor) := NatIso.isIso_of_isIso_app _
    exact ⟨asIso (Functor.whiskerRight τ SSet.π₀Functor)⟩
  | refl F => exact ⟨Iso.refl _⟩
  | symm F G _ ih => exact ⟨ih.some.symm⟩
  | trans F G H _ _ ih₁ ih₂ => exact ⟨ih₁.some ≪≫ ih₂.some⟩

/-- It is weak equivalence of diagrams in simplicial sets with the weak homotopy equivalences. -/
theorem areWeaklyEquivalent_iff_weaklyEquivalentDiagrams :
    AreWeaklyEquivalent F G ↔ @HomotopicalAlgebra.WeaklyEquivalentDiagrams D _ SSet.{u} _
      ⟨fun _ _ f => HigherCat.IsWeakEquivalence f⟩ F G :=
  Iff.rfl

/-- Of two weakly equivalent diagrams, the arrows at the same place are both weak equivalences or
both not. -/
theorem isWeakEquivalence_map_iff (h : AreWeaklyEquivalent F G) {x y : D} (f : x ⟶ y) :
    IsWeakEquivalence (F.map f) ↔ IsWeakEquivalence (G.map f) := by
  induction h with
  | rel F G h =>
    obtain ⟨τ, hτ⟩ := h
    have hn := τ.naturality f
    exact ⟨fun hF => (hτ x).of_comp_left (hn ▸ hF.comp (hτ y)),
      fun hG => (hτ y).of_comp_right (hn ▸ (hτ x).comp hG)⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The discrete space of two points. -/
abbrev twoPoints : SSet.{0} :=
  discrete.obj Bool

/-- The constant endomorphism of the discrete space of two points. -/
abbrev collapse : twoPoints ⟶ twoPoints :=
  discrete.map (↾fun _ => true)

/-- The identity and a constant map of two points agree at both objects and are not weakly
equivalent diagrams. -/
theorem not_areWeaklyEquivalent_id_collapse :
    ¬ AreWeaklyEquivalent (ComposableArrows.mk₁ (𝟙 twoPoints))
      (ComposableArrows.mk₁ collapse) := by
  intro h
  obtain ⟨e⟩ := nonempty_π₀_iso h
  have h01 := e.hom.naturality (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  have key : ∀ p : SSet.π₀ twoPoints, e.hom.app 1 p = SSet.mapπ₀ collapse (e.hom.app 0 p) :=
    fun p => (congrArg (e.hom.app 1) (SSet.mapπ₀_id_apply p).symm).trans
      (ConcreteCategory.congr_hom h01 p)
  have hinj : Function.Injective (SSet.mapπ₀ collapse) := by
    intro p q hpq
    obtain ⟨p', rfl⟩ := ((isIso_iff_bijective (e.hom.app 0)).1 inferInstance).2 p
    obtain ⟨q', rfl⟩ := ((isIso_iff_bijective (e.hom.app 0)).1 inferInstance).2 q
    exact congrArg _ (((isIso_iff_bijective (e.hom.app 1)).1 inferInstance).1
      ((key p').trans (hpq.trans (key q').symm)))
  have h2 : (π₀DiscreteEquiv Bool).symm true = (π₀DiscreteEquiv Bool).symm false :=
    hinj (rfl : SSet.mapπ₀ collapse ((π₀DiscreteEquiv Bool).symm true) =
      SSet.mapπ₀ collapse ((π₀DiscreteEquiv Bool).symm false))
  exact Bool.noConfusion ((π₀DiscreteEquiv Bool).symm.injective h2)

/-- One natural weak equivalence is not enough: two points going to one point are weakly
equivalent to two points going to the ends of an interval, and no natural weak equivalence leads
from the first diagram to the second. -/
theorem exists_areWeaklyEquivalent_no_map :
    ∃ F G : ComposableArrows SSet.{0} 1, AreWeaklyEquivalent F G ∧
      ¬ ∃ τ : F ⟶ G, ∀ x, IsWeakEquivalence (τ.app x) := by
  let endOf : Bool → Fin 2 := fun b => if b then 1 else 0
  let ends : twoPoints ⟶ Δ[1] :=
    { app := fun n => ↾fun b => SSet.stdSimplex.const 1 (endOf b) n
      naturality := fun n m f => rfl }
  let G : ComposableArrows SSet.{0} 1 := ComposableArrows.mk₁ ends
  let F : ComposableArrows SSet.{0} 1 :=
    ComposableArrows.mk₁ (ends ≫ SSet.stdSimplex.isTerminalObj₀.from _)
  refine ⟨F, G, .symm _ _ (.rel _ _ ⟨ComposableArrows.homMk₁ (𝟙 _)
    (SSet.stdSimplex.isTerminalObj₀.from _) (Category.id_comp _).symm, ?_⟩), ?_⟩
  · intro x
    fin_cases x
    · exact isWeakEquivalence_id _
    · exact isWeakEquivalence_stdSimplex_one_from
  · rintro ⟨τ, hτ⟩
    have h := τ.naturality (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    have h' : ∀ b : Bool, (SSet.stdSimplex.const 1 (endOf ((τ.app 0).app (op ⦋0⦌) b))
        (op ⦋0⦌) : (Δ[1] : SSet.{0}) _⦋0⦌) =
          (τ.app 1).app (op ⦋0⦌) ((SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{0})).app _
            (SSet.stdSimplex.const 1 (endOf b) (op ⦋0⦌))) := fun b =>
      (congrArg (fun φ => φ.app (op ⦋0⦌) b) h).symm
    have hend : ∀ c d : Bool,
        (SSet.stdSimplex.const 1 (endOf c) (op ⦋0⦌) : (Δ[1] : SSet.{0}) _⦋0⦌) =
          SSet.stdSimplex.const 1 (endOf d) (op ⦋0⦌) → c = d := by
      intro c d e
      have e' := congrArg (fun x => SSet.stdSimplex.obj₀Equiv x) e
      revert e'
      cases c <;> cases d <;> decide
    have hsame : (τ.app 0).app (op ⦋0⦌) true = (τ.app 0).app (op ⦋0⦌) false :=
      hend _ _ ((h' true).trans ((congrArg _ (SSet.stdSimplex.obj₀Equiv.injective
        (Subsingleton.elim (α := Fin 1) _ _))).trans (h' false).symm))
    have hinj := (bijective_mapπ₀_of_isWeakEquivalence (hτ 0)).1
      (a₁ := (π₀DiscreteEquiv Bool).symm true) (a₂ := (π₀DiscreteEquiv Bool).symm false)
      (congrArg SSet.π₀.mk hsame)
    exact Bool.noConfusion ((π₀DiscreteEquiv Bool).symm.injective hinj)

/-- The components do not decide weak equivalence: no zigzag joins the point to the nerve of a
non-trivial group. -/
theorem not_areWeaklyEquivalent_nerve_point (G : Type) [Group G] [Nontrivial G] :
    ¬ AreWeaklyEquivalent ((Functor.const (Discrete PUnit.{1})).obj (nerve (SingleObj G)))
      ((Functor.const (Discrete PUnit.{1})).obj (discrete.obj PUnit.{1})) := by
  have key : ∀ {F F' : Discrete PUnit.{1} ⥤ SSet.{0}}, AreWeaklyEquivalent F F' →
      ((∀ a : F.obj ⟨⟨⟩⟩ ⟶ discrete.obj PUnit.{1}, IsWeakEquivalence a) ↔
        ∀ a : F'.obj ⟨⟨⟩⟩ ⟶ discrete.obj PUnit.{1}, IsWeakEquivalence a) := by
    have uniq : ∀ (X : SSet.{0}) (a b : X ⟶ discrete.obj PUnit.{1}), a = b := fun X a b =>
      discreteHomEquiv.injective (funext fun _ => rfl)
    intro F F' h
    induction h with
    | rel F F' h =>
      obtain ⟨τ, hτ⟩ := h
      refine ⟨fun hF a => (hτ _).of_comp_left (hF _), fun hF a => ?_⟩
      rw [uniq _ a (τ.app _ ≫ discreteHomEquiv.symm fun _ => ⟨⟩)]
      exact (hτ _).comp (hF _)
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  intro h
  have hpt : ∀ a : discrete.obj PUnit.{1} ⟶ discrete.obj PUnit.{1}, IsWeakEquivalence a := by
    intro a
    rw [show a = 𝟙 _ from discreteHomEquiv.injective (funext fun _ => rfl)]
    exact isWeakEquivalence_id _
  obtain ⟨a, -, ha⟩ := exists_bijective_mapπ₀_not_isWeakEquivalence G
  exact ha ((key h).2 hpt a)

/-- The interval and the point are weakly equivalent diagrams that are not isomorphic: the relation
is wider than isomorphism. -/
theorem areWeaklyEquivalent_interval_point_not_iso :
    AreWeaklyEquivalent ((Functor.const (Discrete PUnit.{1})).obj (Δ[1] : SSet.{0}))
        ((Functor.const (Discrete PUnit.{1})).obj Δ[0]) ∧
      IsEmpty ((Functor.const (Discrete PUnit.{1})).obj (Δ[1] : SSet.{0}) ≅
        (Functor.const (Discrete PUnit.{1})).obj Δ[0]) := by
  refine ⟨.rel _ _ ⟨(Functor.const _).map (SSet.stdSimplex.isTerminalObj₀.from _),
    fun _ => isWeakEquivalence_stdSimplex_one_from⟩, ⟨fun e => ?_⟩⟩
  have h : Function.Injective ((e.app ⟨⟨⟩⟩).hom.app (op ⦋0⦌)) :=
    ((isIso_iff_bijective _).1 inferInstance).1
  have h' := h (a₁ := SSet.stdSimplex.const 1 0 _) (a₂ := SSet.stdSimplex.const 1 1 _)
    (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  exact absurd (congrArg (fun x => SSet.stdSimplex.obj₀Equiv x) h') (by decide)

end NaturalWeakEquivalenceSanity

end CobordismProgram
