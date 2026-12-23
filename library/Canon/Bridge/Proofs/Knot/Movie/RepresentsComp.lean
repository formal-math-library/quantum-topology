import Canon.Knot.Movie
import Canon.Bridge.Proofs.Knot.Movie.Exist.SameFrames
import Canon.Lemmas.Knot.Cobordism.Isotopy
import Canon.Lemmas.Knot.Cobordism.Symm

/-!
# Isotopies and stacks of presented cobordisms

A cobordism isotopic to a presented one is presented by the same movie, and two movies one after
the other present the stack of what they present.

## Main results

* `Knot.Movie.Represents.of_isotopicB`, `Knot.Movie.Represents.comp`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Knot

/-- A cobordism isotopic to a presented one is presented. -/
theorem Movie.Represents.of_isotopicB {X Y : Σ P : Diagram.PD, P.Orientation} {m : Movie X Y}
    {F : Frame X} {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z)} {G : Frame Y}
    {S S' : LinkCobordism F.link G.link} (h : m.Represents F J G S) (hS : S.IsotopicB S') :
    m.Represents F J G S' := by
  rcases m with _ | ⟨_ | ⟨m, s'⟩, s⟩
  · obtain ⟨hJ, rfl, hiso⟩ := (Movie.represents_nil F G J S).1 h
    exact (Movie.represents_nil F F J S').2 ⟨hJ, rfl, hS.symm.comp hiso⟩
  · obtain ⟨hJ, F', G', I, E', I', hI, hE, hI', hiso⟩ :=
      (Movie.represents_single s F J G S).1 h
    exact (Movie.represents_single s F J G S').2
      ⟨hJ, F', G', I, E', I', hI, hE, hI', hS.symm.comp hiso⟩
  · obtain ⟨J', H, S₁, E, hJ, h₁, h₂, hiso⟩ := (Movie.represents_snoc_snoc m s' s F J G S).1 h
    exact (Movie.represents_snoc_snoc m s' s F J G S').2
      ⟨J', H, S₁, E, hJ, h₁, h₂, hS.symm.comp hiso⟩

/-- A movie followed by a movie presents the stack of what the two present, with some frames
between its ends. -/
theorem Movie.Represents.comp {X Y Z : Σ P : Diagram.PD, P.Orientation} {m : Movie X Y}
    {F : Frame X} {J : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z)} {G : Frame Y}
    {S : LinkCobordism F.link G.link} (h : m.Represents F J G S) (m' : Movie Y Z) :
    ∀ {J' : List (Σ Z : Σ P : Diagram.PD, P.Orientation, Frame Z)} {H : Frame Z}
      {S' : LinkCobordism G.link H.link}, m'.Represents G J' H S' →
      ∃ J'', Movie.Represents (@Quiver.Path.comp _ movieQuiver _ _ _ m m') F J'' H
        (S.stack S') := by
  induction m' with
  | nil =>
    intro J' H S' h'
    obtain ⟨-, rfl, hiso⟩ := (Movie.represents_nil _ _ _ _).1 h'
    exact ⟨J, h.of_isotopicB ((LinkCobordism.IsotopicB.stack_right S hiso).comp
      (LinkCobordism.isotopic_stack_cylinder S).symm).symm⟩
  | @cons W V m' s ih =>
    intro J' H S' h'
    -- the cobordism is cut at the last frame but one
    obtain ⟨K, J'', S₁, E, h₁, h₂, hiso⟩ :
        ∃ (K : Frame W) (J'' : _) (S₁ : LinkCobordism G.link K.link)
          (E : LinkCobordism K.link H.link),
          Movie.Represents m' G J'' K S₁ ∧ s.IsShownBy K H E ∧ S'.IsotopicB (S₁.stack E) := by
      rcases m' with _ | ⟨m'', s''⟩
      · obtain ⟨rfl, hs⟩ := (Movie.represents_single s G J' H S').1 h'
        exact ⟨G, [], LinkCobordism.cylinder G.link, S',
          (Movie.represents_nil G G [] _).2 ⟨rfl, rfl, (LinkCobordism.isotopic_stack_cylinder _).comp
            (LinkCobordism.isotopic_stack_cylinder _).symm⟩, hs,
          LinkCobordism.isotopic_cylinder_stack S'⟩
      · obtain ⟨J'', K, S₁, E, -, h₁, h₂, hiso⟩ :=
          (Movie.represents_snoc_snoc m'' s'' s G J' H S').1 h'
        exact ⟨K, J'', S₁, E, h₁, h₂, hiso⟩
    obtain ⟨I, hI⟩ := ih h₁
    have hS : (S.stack S').IsotopicB ((S.stack S₁).stack E) :=
      (LinkCobordism.IsotopicB.stack_right S hiso).comp
        (LinkCobordism.isotopic_stack_assoc S S₁ E).symm
    rcases hm : @Quiver.Path.comp _ movieQuiver _ _ _ m m' with _ | ⟨m₀, s₀⟩ <;> rw [hm] at hI
    · obtain ⟨-, rfl, hiso'⟩ := (Movie.represents_nil _ _ _ _).1 hI
      refine ⟨[], ?_⟩
      rw [@Quiver.Path.comp_cons _ movieQuiver, hm]
      obtain ⟨F', G', A, B, C, hA, hB, hC, hE⟩ := h₂
      exact (Movie.represents_single s F [] H _).2 ⟨rfl, F', G', A, B, C, hA, hB, hC,
        (hS.comp ((LinkCobordism.IsotopicB.stack_left hiso' E).comp
          (LinkCobordism.isotopic_cylinder_stack E).symm)).comp hE⟩
    · refine ⟨I ++ [⟨W, K⟩], ?_⟩
      rw [@Quiver.Path.comp_cons _ movieQuiver, hm]
      exact (Movie.represents_snoc_snoc m₀ s₀ s F _ H _).2
        ⟨I, K, S.stack S₁, E, rfl, hI, h₂, hS⟩

end Knot

end
