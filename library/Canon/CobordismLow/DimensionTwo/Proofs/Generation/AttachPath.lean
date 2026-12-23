import Canon.CobordismLow.DimensionTwo.Proofs.Generation.MemberClasses
import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairAssembly

/-!
# Attaching along a path of maps

When a diagram with a cell attached is, up to a local map, another one, then so is the diagram
with the cell attached along any map joined to the first by a path of maps of the cell, the
boundary staying in the smaller diagram.  Attaching the cell along a part of the cobase change of
its boundary is attaching the cobase change.

## Main results

* `CobordismLow.Local.isLocal_insertParam_interval`: the ends of a cylinder are local.
* `CobordismLow.Local.exists_attached_of_path`: attachments along joined maps.
* `CobordismLow.Local.exists_attached_of_isPushout`: attachments along a cobase change.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat

namespace CobordismLow.Local

variable {N : ℕ}

/-- A parameter of the interval is local. -/
theorem isLocal_insertParam_interval (X : Diagram N) (t : (Δ[1] : SSet.{0}) _⦋0⦌) :
    IsLocal (insertParam X t) := isLocal_of_levelwise fun d ↦
  (HigherCat.Bridge.isWeakEquivalence_iff _).1 <| by
    have hfst : Canon.IsWeakEquivalence
        (CartesianMonoidalCategory.fst (X.obj d) (Δ[1] : SSet.{0})) :=
      (Canon.IsWeakEquivalence.comp_iff_right (Canon.isWeakEquivalence_ι (X.obj d)).1).1
        (by rw [SSet.ι₀_fst]; exact Canon.IsWeakEquivalence.id _)
    refine (Canon.IsWeakEquivalence.comp_iff_left hfst).1 ?_
    rw [show (insertParam X t).app d ≫ CartesianMonoidalCategory.fst _ _ = 𝟙 _ from
      CartesianMonoidalCategory.lift_fst _ _]
    exact Canon.IsWeakEquivalence.id _

variable {O K X Y : Diagram N}

/-- A parameter is natural in the diagram. -/
theorem insertParam_naturality (i : O ⟶ K) {S : SSet.{0}} (s : S _⦋0⦌) :
    i ≫ insertParam K s = insertParam O s ≫ Functor.whiskerRight i (tensorRight S) := by
  refine NatTrans.ext (funext fun d ↦ CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;>
    simp [insertParam]

/-- **Attaching along a path.** If the diagram with the cell attached at one end of a path of maps
of the cell is up to a local map the target, so is that at any other parameter, when the boundary
of the cell stays in the smaller diagram along the path. -/
theorem exists_attached_of_path {i : O ⟶ K} [Mono i] {inc : X ⟶ Y}
    (v : O ⋙ tensorRight Δ[1] ⟶ X) (x : K ⋙ tensorRight Δ[1] ⟶ Y)
    (hv : v ≫ inc = Functor.whiskerRight i (tensorRight Δ[1]) ≫ x)
    (s t : (Δ[1] : SSet.{0}) _⦋0⦌)
    (h : ∃ (P : Diagram N) (a : X ⟶ P) (c : K ⟶ P) (e : P ⟶ Y),
      IsPushout (insertParam O s ≫ v) i a c ∧ IsLocal e ∧ a ≫ e = inc ∧
        c ≫ e = insertParam K s ≫ x) :
    ∃ (P : Diagram N) (a : X ⟶ P) (c : K ⟶ P) (e : P ⟶ Y),
      IsPushout (insertParam O t ≫ v) i a c ∧ IsLocal e ∧ a ≫ e = inc ∧
        c ≫ e = insertParam K t ≫ x := by
  let iI := Functor.whiskerRight i (tensorRight (Δ[1] : SSet.{0}))
  have : Mono iI := mono_whiskerRight _ _
  let Q := pushout v iI
  let eQ : Q ⟶ Y := pushout.desc inc x hv
  have hvr : ∀ r : (Δ[1] : SSet.{0}) _⦋0⦌,
      (insertParam O r ≫ v) ≫ inc = i ≫ insertParam K r ≫ x := fun r ↦ by
    rw [Category.assoc, hv, ← Category.assoc, ← Category.assoc, insertParam_naturality i r]
  -- the diagram at one parameter includes locally in that of the whole path
  have key : ∀ (r : (Δ[1] : SSet.{0}) _⦋0⦌) {P : Diagram N} {a : X ⟶ P} {c : K ⟶ P}
      (sq : IsPushout (insertParam O r ≫ v) i a c),
      ∃ g : P ⟶ Q, IsLocal g ∧ a ≫ g = pushout.inl v iI ∧
        c ≫ g = insertParam K r ≫ pushout.inr v iI := fun r P a c sq ↦ by
    refine ⟨sq.desc (pushout.inl v iI) (insertParam K r ≫ pushout.inr v iI) ?_, ?_,
      sq.inl_desc _ _ _, sq.inr_desc _ _ _⟩
    · rw [Category.assoc, pushout.condition, ← Category.assoc, ← insertParam_naturality i r,
        Category.assoc]
    · refine IsLocal.pushout_map sq (IsPushout.of_hasPushout v iI) (p := insertParam O r)
        (q := 𝟙 X) (r := insertParam K r) (Category.comp_id _) (insertParam_naturality i r) ?_
        (sq.inr_desc _ _ _) (isLocal_insertParam_interval O r) (isLocal_of_isIso _)
        (isLocal_insertParam_interval K r)
      rw [Category.id_comp]
      exact sq.inl_desc _ _ _
  obtain ⟨P, a, c, e, sq, he, hae, hce⟩ := h
  obtain ⟨g, hg, hag, hcg⟩ := key s sq
  have heQ : IsLocal eQ := hg.of_comp_left (show IsLocal (g ≫ eQ) by
    have : g ≫ eQ = e := sq.hom_ext
      (by rw [← Category.assoc, hag, pushout.inl_desc, hae])
      (by rw [← Category.assoc, hcg, Category.assoc, pushout.inr_desc, hce])
    rwa [this])
  let sq' := IsPushout.of_hasPushout (insertParam O t ≫ v) i
  obtain ⟨g', hg', hag', hcg'⟩ := key t sq'
  exact ⟨_, _, _, g' ≫ eQ, sq', hg'.comp heQ,
    by rw [← Category.assoc, hag', pushout.inl_desc],
    by rw [← Category.assoc, hcg', Category.assoc, pushout.inr_desc]⟩

/-- **Attaching along a cobase change.** An attachment along the composite with a cobase change is
one along the cobase change. -/
theorem exists_attached_of_isPushout {O' K' : Diagram N} {w : O ⟶ O'} {i : O ⟶ K}
    {i' : O' ⟶ K'} {k : K ⟶ K'} (sq : IsPushout w i i' k) {inc : X ⟶ Y} {v : O' ⟶ X}
    {x : K' ⟶ Y} (hv : v ≫ inc = i' ≫ x)
    (h : ∃ (P : Diagram N) (a : X ⟶ P) (c : K ⟶ P) (e : P ⟶ Y),
      IsPushout (w ≫ v) i a c ∧ IsLocal e ∧ a ≫ e = inc ∧ c ≫ e = k ≫ x) :
    ∃ (P : Diagram N) (a : X ⟶ P) (c : K' ⟶ P) (e : P ⟶ Y),
      IsPushout v i' a c ∧ IsLocal e ∧ a ≫ e = inc ∧ c ≫ e = x := by
  obtain ⟨P, a, c, e, sqP, he, hae, hce⟩ := h
  have hw : w ≫ v ≫ a = i ≫ c := by rw [← Category.assoc]; exact sqP.w
  refine ⟨P, a, sq.desc (v ≫ a) c hw, e, ?_, he, hae, ?_⟩
  · refine IsPushout.of_left (h₁₁ := w) (v₁₁ := i) (h₂₁ := k) (v₁₂ := i') ?_
      (sq.inl_desc _ _ _).symm sq
    rw [sq.inr_desc]
    exact sqP
  · refine sq.hom_ext ?_ ?_
    · rw [← Category.assoc, sq.inl_desc, Category.assoc, hae, hv]
    · rw [← Category.assoc, sq.inr_desc, hce]

end CobordismLow.Local
