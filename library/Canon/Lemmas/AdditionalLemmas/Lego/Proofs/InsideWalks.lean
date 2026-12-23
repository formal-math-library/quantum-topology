/-
Walks of moves inside a piece, composed of walks of models of small pieces.
-/
import Canon.Lemmas.BordismPresentation.Markings.Proofs.Lego.Assembly
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Model
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Nested
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PushWalks
import Canon.Surface.LegoTeichmuller.Proofs.Connectivity

/-!
# Walks inside a piece

A walk in the graph of moves is inside a set when it is composed of walks of models of places of
moves in this set.  Markings which agree outside a place of moves are joined by such a walk.  Walks
inside a piece come from a model of this piece, so they are determined by their ends up to homotopy
if the complex of the model is simply connected.

## Main definitions

* `AdditionalLemmas.Lego.InsideWalk`: the walks.

## Main results

* `AdditionalLemmas.Lego.exists_insideWalk`: existence.
* `AdditionalLemmas.Lego.InsideWalk.homotopic`: uniqueness.
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph BordismPresentation BordismPresentation.Markings
  BordismPresentation.FlagWalks

noncomputable section

namespace AdditionalLemmas.Lego

section Graph

variable {V : Type*} {G : SimpleGraph V}

/-- A walk runs through its vertices. -/
theorem runsThrough_support {a b : V} (p : G.Walk a b) : RunsThrough p.support p := by
  induction p with
  | nil => exact .nil _
  | @cons a b c h p ih =>
    have hs := p.cons_tail_support
    rw [← hs] at ih
    rw [Walk.support_cons, ← hs]
    exact .cons (p := .cons h .nil) (by simp) ih

/-- Renaming the ends of a walk keeps its vertices. -/
theorem RunsThrough.copy {a b a' b' : V} {L : List V} {p : G.Walk a b} (h : RunsThrough L p)
    (ha : a = a') (hb : b = b') : RunsThrough L (p.copy ha hb) := by
  subst ha hb
  exact h

end Graph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S}

/-- The walk from the first to the second standard marking is *inside* the set: it is composed of
walks of models of places of moves in the set. -/
inductive InsideWalk (W : Set S) :
    ∀ M N : StandardMarking X, (Surface.legoGraph X).Walk (cls M) (cls N) → Prop
  | nil (M : StandardMarking X) : InsideWalk W M M .nil
  | append {M N P : StandardMarking X} {p : (Surface.legoGraph X).Walk (cls M) (cls N)}
    {q : (Surface.legoGraph X).Walk (cls N) (cls P)} (hp : InsideWalk W M N p)
    (hq : InsideWalk W N P q) : InsideWalk W M P (p.append q)
  | model {V : Set S} (hVW : V ⊆ W) (hV : Marking.IsMovePiece V) {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] [IsManifold (𝓡∂ 2) ∞ Y] [T2Space Y]
    {Z : ESurface (𝓡∂ 2) Y} {π : Y → S} {M : Marking X} (hπ : IsInnerModel Z M V π)
    (hM : M.IsStandard) {R R' : StandardMarking Z}
    (p : (Surface.legoGraph Z).Walk (cls R) (cls R')) :
    InsideWalk W (pushStd hπ hM R) (pushStd hπ hM R') (pushWalk hπ hM p)

variable {g n : ℕ} {M N : StandardMarking X} {V W : Set S}

/-- A walk inside a set is inside a larger one. -/
theorem InsideWalk.mono {p : (Surface.legoGraph X).Walk (cls M) (cls N)} (h : InsideWalk V M N p)
    (hVW : V ⊆ W) : InsideWalk W M N p := by
  induction h with
  | nil M => exact .nil M
  | append _ _ ih ih' => exact ih.append ih'
  | model hV' hV hπ hM p => exact .model (hV'.trans hVW) hV hπ hM p

/-- A walk is inside the place of moves of a model if it runs through the classes of a walk of the
model. -/
theorem InsideWalk.of_runsThrough (hVW : V ⊆ W) (hV : Marking.IsMovePiece V) {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y] [IsManifold (𝓡∂ 2) ∞ Y] [T2Space Y]
    {Z : ESurface (𝓡∂ 2) Y} {π : Y → S} {M₀ : Marking X} (hπ : IsInnerModel Z M₀ V π)
    (hM₀ : M₀.IsStandard) {R R' : StandardMarking Z}
    (p : (Surface.legoGraph Z).Walk (cls R) (cls R')) (hM : pushStd hπ hM₀ R = M)
    (hN : pushStd hπ hM₀ R' = N) {q : (Surface.legoGraph X).Walk (cls M) (cls N)}
    (hq : RunsThrough (p.support.map (pushClass hπ hM₀)) q) : InsideWalk W M N q := by
  subst hM hN
  have h := (runsThrough_support p).mapWalk
    (e := fun _ _ h => stepWalk (near_push hπ hM₀ h)) fun _ _ _ => length_stepWalk_le _
  obtain rfl : q = pushWalk hπ hM₀ p := hq.eq h
  exact .model hVW hV hπ hM₀ p

/-- **Existence.**  Standard markings which agree outside a place of moves are joined by a walk
inside it. -/
theorem exists_insideWalk (hS : IsOfType S g n 0) (hV : Marking.IsMovePiece V)
    (h : Marking.AgreeOutside V M.1 N.1) :
    ∃ p : (Surface.legoGraph X).Walk (cls M) (cls N), InsideWalk V M N p := by
  obtain ⟨Y, _, _, _, Z, π, hπ, hY⟩ := exists_isInnerModel hS h.1
  have := Z.t2Space
  obtain ⟨R, hR, hRM⟩ := hπ.exists_push_eq (agreeOutside_refl h.1) M.2
  obtain ⟨R', hR', hRN⟩ := hπ.exists_push_eq h N.2
  obtain ⟨a, b, hab⟩ : ∃ a b, IsOfType Y a b 0 := by
    rcases hV with hV | hV | hV
    exacts [⟨_, _, hY _ _ hV⟩, ⟨_, _, hY _ _ hV⟩, ⟨_, _, hY _ _ hV⟩]
  obtain ⟨p⟩ := reachable_legoGraph Z hab hR hR'
  have h' : ∃ q, InsideWalk V (pushStd hπ M.2 ⟨R, hR⟩) (pushStd hπ M.2 ⟨R', hR'⟩) q :=
    ⟨_, .model Subset.rfl hV hπ M.2 (R := ⟨R, hR⟩) (R' := ⟨R', hR'⟩) p⟩
  rwa [show pushStd hπ M.2 ⟨R, hR⟩ = M from Subtype.ext hRM,
    show pushStd hπ M.2 ⟨R', hR'⟩ = N from Subtype.ext hRN] at h'

omit [T2Space S] in
/-- Different standard markings of a model are carried to different ones. -/
theorem pushStd_injective {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold I' ∞ Y]
    {Z : ESurface I' Y} {π : Y → S} {M : Marking X} (hπ : IsInnerModel Z M V π)
    (hM : M.IsStandard) : Function.Injective (pushStd hπ hM) := fun _ _ h =>
  Subtype.ext (push_injective hπ (congrArg Subtype.val h))

/-- **Lifts.**  A walk inside a piece comes from every model of the piece. -/
theorem InsideWalk.exists_lift {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    [IsManifold (𝓡∂ 2) ∞ Y] [T2Space Y] {Z : ESurface (𝓡∂ 2) Y} {π : Y → S} {M₀ : Marking X}
    (hW : IsInnerModel Z M₀ W π) (hM₀ : M₀.IsStandard)
    {p : (Surface.legoGraph X).Walk (cls M) (cls N)} (h : InsideWalk W M N p)
    (R : StandardMarking Z) (hR : pushStd hW hM₀ R = M) :
    ∃ (R' : StandardMarking Z) (hR' : pushStd hW hM₀ R' = N)
      (q : (Surface.legoGraph Z).Walk (cls R) (cls R')),
      (pushWalk hW hM₀ q).copy (congrArg cls hR) (congrArg cls hR') = p := by
  induction h generalizing R with
  | nil M => exact ⟨R, hR, .nil, by subst hR; rfl⟩
  | append _ _ ih ih' =>
    obtain ⟨R₁, hR₁, q, rfl⟩ := ih R hR
    obtain ⟨R₂, hR₂, q', rfl⟩ := ih' R₁ hR₁
    refine ⟨R₂, hR₂, q.append q', ?_⟩
    subst hR hR₁ hR₂
    exact mapWalk_append _ _ q q'
  | @model V hVW hV Y' _ _ _ _ Z' π' M' hπ hM' Q Q' p =>
    have hN : (hW.push R.1) = hπ.push Q.1 := congrArg Subtype.val hR
    have hag := agreeOutside_self_push hπ Q.1
    have hπN : IsInnerModel Z' (hW.push R.1) V π' :=
      isInnerModel_of_agreeOutside hπ (hN ▸ hag)
    obtain ⟨ρ, hρ, e⟩ := exists_nested hW hπN hVW
    have hpush : ∀ A : Marking Z', hW.push (hρ.push A) = hπ.push A := fun A =>
      (push_push hW hπN hVW hρ e A).trans (push_base hπ hπN (hN ▸ hag) A)
    have hQ : pushStd hρ R.2 Q = R :=
      pushStd_injective hW hM₀ (Subtype.ext ((hpush Q.1).trans hN.symm))
    have hQ' : pushStd hW hM₀ (pushStd hρ R.2 Q') = pushStd hπ hM' Q' := Subtype.ext (hpush Q'.1)
    refine ⟨pushStd hρ R.2 Q', hQ', (pushWalk hρ R.2 p).copy (congrArg cls hQ) rfl, ?_⟩
    have h₁ := (runsThrough_support p).mapWalk
      (e := fun _ _ h => stepWalk (near_push hπ hM' h)) fun _ _ _ => length_stepWalk_le _
    have h₂ := (((runsThrough_support p).mapWalk
      (e := fun _ _ h => stepWalk (near_push hρ R.2 h)) fun _ _ _ => length_stepWalk_le _).copy
        (congrArg cls hQ) rfl).mapWalk
      (e := fun _ _ h => stepWalk (near_push hW hM₀ h)) fun _ _ _ => length_stepWalk_le _
    refine (h₂.copy _ _).eq ?_
    rw [List.map_map, show (fun a => pushClass hW hM₀ a) ∘ (fun a => pushClass hρ R.2 a) =
      fun a => pushClass hπ hM' a from funext fun ⟨_, A, hA, _⟩ => Subtype.ext <| by
        subst hA
        exact congrArg Marking.toClass (hpush A)]
    exact h₁

/-- The types of the places of relations. -/
def IsSmallType (g b : ℕ) : Prop :=
  (g = 0 ∧ 3 ≤ b ∧ b ≤ 5) ∨ (g = 1 ∧ 1 ≤ b ∧ b ≤ 2)

omit [FiniteDimensional ℝ E] [T2Space S] in
/-- A place of relations which is adapted to a marking has one of finitely many types. -/
theorem exists_isSmallType {M : Marking X} (hU : M.IsAdapted W) (hW : Marking.IsRelationPiece W) :
    ∃ g b, IsSmallType g b ∧ IsOfType W g 0 b := by
  obtain ⟨h, b, hT, hb⟩ := exists_isOfType hU
  have h1 : h = 1 → 1 ≤ b := fun h1 => by
    by_contra hb0
    have h0 := (ncard_eq_zero (finite_inner M W)).1 (by omega : (inner M W).ncard = 0)
    obtain ⟨T, hcard, hT'⟩ := exists_isCore_of_inner_eq_empty hU h0
    have := (eq_of_isOfType hT (hcard ▸ hT'.isOfType_piece hU)).1
    omega
  refine ⟨h, b, ?_, hT⟩
  rcases hW with ⟨b', hb', h'⟩ | ⟨b', hb', h'⟩
  · obtain ⟨rfl, rfl⟩ := eq_of_isOfType hT h'
    exact .inl ⟨rfl, by omega, hb'⟩
  · obtain ⟨rfl, rfl⟩ := eq_of_isOfType hT h'
    exact .inr ⟨rfl, h1 rfl, hb'⟩

/-- The complexes of moves of all surfaces of this type are simply connected. -/
def IsSimplyConnectedType (g b : ℕ) : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    [IsManifold (𝓡∂ 2) ∞ Y] [T2Space Y] (Z : ESurface (𝓡∂ 2) Y), IsOfType Y g b 0 →
    (Surface.legoGraph Z).IsSimplyConnectedWith (relatorCells Z)

/-- **Uniqueness.**  Walks inside a piece are determined by their ends up to homotopy, if the
complexes of moves of the surfaces of its type are simply connected. -/
theorem InsideWalk.homotopic {h b : ℕ} (hT : IsSimplyConnectedType h b) (hS : IsOfType S g n 0)
    (hW : IsOfType W h 0 b) (hMN : Marking.AgreeOutside W M.1 N.1)
    {p q : (Surface.legoGraph X).Walk (cls M) (cls N)} (hp : InsideWalk W M N p)
    (hq : InsideWalk W M N q) : WalkHomotopic (relatorCells X) p q := by
  obtain ⟨Y, _, _, _, Z, π, hπ, hY⟩ := exists_isInnerModel hS hMN.1
  have := Z.t2Space
  obtain ⟨R, hR, hRM⟩ := hπ.exists_push_eq (agreeOutside_refl hMN.1) M.2
  have hRM' : pushStd hπ M.2 ⟨R, hR⟩ = M := Subtype.ext hRM
  obtain ⟨R₁, h₁, p', rfl⟩ := hp.exists_lift hπ M.2 ⟨R, hR⟩ hRM'
  obtain ⟨R₂, h₂, q', rfl⟩ := hq.exists_lift hπ M.2 ⟨R, hR⟩ hRM'
  obtain rfl := pushStd_injective hπ M.2 (h₁.trans h₂.symm)
  have key := pushWalk_homotopic hπ M.2 ((hT Z (hY _ _ hW)).homotopic p' q')
  generalize congrArg cls hRM' = e₁, congrArg cls h₁ = e₂
  revert e₁ e₂
  generalize cls M = a, cls N = b
  rintro rfl rfl
  exact key

end AdditionalLemmas.Lego
