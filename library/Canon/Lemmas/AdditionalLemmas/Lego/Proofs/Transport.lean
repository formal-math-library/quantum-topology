/-
Flat labels along walks inside pieces.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.FlatLabels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.Squares
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.InsideWalks

/-!
# Flat labels inside pieces

Let labels of the pairs of classes of standard markings cancel along the cells of the complex of
moves.  Their product along a walk inside a place of moves depends only on the two markings at the
ends, if the complexes of moves of the surfaces of these types are simply connected.

## Main definitions

* `AdditionalLemmas.Lego.Joins θ W M N γ`: some walk inside `W` from `M` to `N` has the label `γ`.

## Main results

* `AdditionalLemmas.Lego.Joins.unique`
* `AdditionalLemmas.Lego.Joins.square`
-/

open scoped Manifold ContDiff
open Set Surface SimpleGraph BordismPresentation.Markings BordismPresentation.FlagWalks
  Published2.Links.TwoComplex

noncomputable section

namespace AdditionalLemmas.Lego

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  {X : ESurface I S} {g n : ℕ} {Γ : Type*} [Group Γ]
  {θ : StandardMarkingClass X → StandardMarkingClass X → Γ} {U V W : Set S}
  {M N P : StandardMarking X} {γ δ : Γ}

variable (X) in
/-- The complex of moves. -/
abbrev moveComplex : TwoComplex (StandardMarkingClass X) :=
  ⟨Surface.legoGraph X, relatorCells X⟩

/-- Flat labels are a cocycle. -/
theorem IsFlat.isCocycle (hθ : IsFlat θ) : IsCocycle (moveComplex X) θ :=
  ⟨fun a b _ => hθ.mul_symm a b, fun _ p hp => (holonomy_eq_prod (K := moveComplex X) hθ.self
    (runsThrough_support p)).trans (hθ.cell p hp (runsThrough_support p))⟩

/-- The complexes of moves of the surfaces of the types of moves are simply connected. -/
def SimpleMoves : Prop :=
  IsSimplyConnectedType 0 3 ∧ IsSimplyConnectedType 0 4 ∧ IsSimplyConnectedType 1 1

/-- The labels along some walk inside `W` from the marking `M` to the marking `N` have the product
`γ`. -/
def Joins (θ : StandardMarkingClass X → StandardMarkingClass X → Γ) (W : Set S)
    (M N : StandardMarking X) (γ : Γ) : Prop :=
  ∃ p : (moveComplex X).Walk (cls M) (cls N), InsideWalk W M N p ∧ holonomy θ p = γ

namespace Joins

/-- The constant walk. -/
theorem refl (θ : StandardMarkingClass X → StandardMarkingClass X → Γ) (W : Set S)
    (M : StandardMarking X) : Joins θ W M M 1 :=
  ⟨_, .nil M, rfl⟩

/-- Walks in succession. -/
theorem trans (h : Joins θ W M N γ) (h' : Joins θ W N P δ) : Joins θ W M P (γ * δ) := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, rfl⟩ := h'
  exact ⟨_, hp.append hq, holonomy_append p q⟩

/-- A walk inside a set is inside a larger one. -/
theorem mono (h : Joins θ V M N γ) (hVW : V ⊆ W) : Joins θ W M N γ :=
  h.imp fun _ h => ⟨h.1.mono hVW, h.2⟩

/-- Equal or neighbouring classes of a model give one label. -/
theorem of_near {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanHalfSpace 2) Y]
    [IsManifold (𝓡∂ 2) ∞ Y] [T2Space Y] {Z : ESurface (𝓡∂ 2) Y} {π : Y → S} {M₀ : Marking X}
    (hθ : IsFlat θ) (hV : Marking.IsMovePiece V) (hπ : IsInnerModel Z M₀ V π) (hM₀ : M₀.IsStandard)
    {R R' : StandardMarking Z} (h : Near (Surface.legoGraph Z) (cls R) (cls R')) :
    Joins θ V (pushStd hπ hM₀ R) (pushStd hπ hM₀ R')
      (θ (cls (pushStd hπ hM₀ R)) (cls (pushStd hπ hM₀ R'))) := by
  refine ⟨_, .model Subset.rfl hV hπ hM₀ (stepWalk h), ?_⟩
  have h1 : RunsThrough [cls R, cls R'] (stepWalk h) := by
    have h2 := RunsThrough.cons (length_stepWalk_le h) (.nil (cls R'))
    rwa [Walk.append_nil] at h2
  refine (holonomy_eq_prod (K := moveComplex X) hθ.self (h1.mapWalk
    (e := fun _ _ h => stepWalk (near_push hπ hM₀ h)) fun _ _ _ => length_stepWalk_le _)).trans ?_
  simp only [List.map_cons, List.map_nil, List.tail_cons, List.zipWith_cons_cons,
    List.zipWith_nil_right, List.prod_cons, List.prod_nil, mul_one]
  rfl

/-- **Uniqueness.** -/
theorem unique (hm : SimpleMoves) (hθ : IsFlat θ) (hS : IsOfType S g n 0)
    (hW : Marking.IsMovePiece W) (hMN : Marking.AgreeOutside W M.1 N.1)
    (h : Joins θ W M N γ) (h' : Joins θ W M N δ) : γ = δ := by
  obtain ⟨p, hp, rfl⟩ := h
  obtain ⟨q, hq, rfl⟩ := h'
  refine hθ.isCocycle.holonomy_eq ?_
  rcases hW with hW | hW | hW
  exacts [hp.homotopic hm.1 hS hW hMN hq, hp.homotopic hm.2.1 hS hW hMN hq,
    hp.homotopic hm.2.2 hS hW hMN hq]

/-- **Existence.** -/
theorem exists_of_agreeOutside (θ : StandardMarkingClass X → StandardMarkingClass X → Γ)
    (hS : IsOfType S g n 0) (hW : Marking.IsMovePiece W) (hMN : Marking.AgreeOutside W M.1 N.1) :
    ∃ γ, Joins θ W M N γ :=
  let ⟨p, hp⟩ := exists_insideWalk hS hW hMN
  ⟨_, p, hp, rfl⟩

/-- Walks inside a piece change a marking only there. -/
theorem agreeOutside (hS : IsOfType S g n 0) (hM : M.1.IsAdapted W) (h : Joins θ W M N γ) :
    Marking.AgreeOutside W M.1 N.1 := by
  obtain ⟨p, hp, -⟩ := h
  obtain ⟨Y, _, _, _, Z, π, hπ, -⟩ := exists_isInnerModel hS hM
  have := Z.t2Space
  obtain ⟨R, hR, hRM⟩ := hπ.exists_push_eq (agreeOutside_refl hM) M.2
  obtain ⟨R', hR', -⟩ := hp.exists_lift hπ M.2 ⟨R, hR⟩ (Subtype.ext hRM)
  rw [← hR']
  exact agreeOutside_self_push hπ R'.1

/-- Walks backwards. -/
theorem symm (hm : SimpleMoves) (hθ : IsFlat θ) (hS : IsOfType S g n 0)
    (hW : Marking.IsMovePiece W) (hM : M.1.IsAdapted W) (h : Joins θ W M N γ) :
    Joins θ W N M γ⁻¹ := by
  obtain ⟨δ, hδ⟩ := exists_of_agreeOutside θ hS hW (agreeOutside_symm (h.agreeOutside hS hM))
  rwa [inv_eq_of_mul_eq_one_right ((h.trans hδ).unique hm hθ hS hW (agreeOutside_refl hM)
    (refl θ W M))]

/-- Values at standard markings which change by the labels inside pieces. -/
theorem equivalence (hm : SimpleMoves) (hθ : IsFlat θ) (hS : IsOfType S g n 0) {P : Type*}
    {W : P → Set S} {M : P → StandardMarking X} (F : P → Γ) (hW : ∀ v, Marking.IsMovePiece (W v))
    (hM : ∀ v, (M v).1.IsAdapted (W v)) :
    Equivalence fun v v' => W v' = W v ∧ Joins θ (W v) (M v) (M v') ((F v)⁻¹ * F v') where
  refl v := ⟨rfl, by simpa using refl θ (W v) (M v)⟩
  symm := fun {v v'} ⟨e, h⟩ => ⟨e.symm, by simpa [e] using h.symm hm hθ hS (hW v) (hM v)⟩
  trans := fun {u v w} ⟨e, h⟩ ⟨e', h'⟩ => ⟨e'.trans e, by
    rw [e] at h'
    simpa [mul_assoc] using h.trans h'⟩

/-- **Squares.**  Labels of changes in disjoint pieces commute. -/
theorem square (hm : SimpleMoves) (hθ : IsFlat θ) (hS : IsOfType S g n 0)
    (hU : Marking.IsMovePiece U) (hV : Marking.IsMovePiece V) (hd : Disjoint U V)
    {M M₁ M₂ M₁₂ : StandardMarking X} (h₁ : Marking.AgreeOutside U M.1 M₁.1)
    (h₁' : Marking.AgreeOutside U M₂.1 M₁₂.1) (h₂ : Marking.AgreeOutside V M.1 M₂.1)
    (h₂' : Marking.AgreeOutside V M₁.1 M₁₂.1) {α α' β β' : Γ} (hα : Joins θ U M M₁ α)
    (hα' : Joins θ U M₂ M₁₂ α') (hβ : Joins θ V M M₂ β) (hβ' : Joins θ V M₁ M₁₂ β') :
    α * β' = β * α' := by
  obtain ⟨p, hp, q, hq, q', hq', p', hp', e⟩ := exists_square hS hU hV hd h₁ h₁' h₂ h₂'
  rw [hα.unique hm hθ hS hU h₁ ⟨p, hp, rfl⟩, hα'.unique hm hθ hS hU h₁' ⟨p', hp', rfl⟩,
    hβ.unique hm hθ hS hV h₂ ⟨q', hq', rfl⟩, hβ'.unique hm hθ hS hV h₂' ⟨q, hq, rfl⟩]
  exact (holonomy_append (K := moveComplex X) p q).symm.trans
    ((hθ.isCocycle.holonomy_eq e).trans (holonomy_append (K := moveComplex X) q' p'))

end Joins

end AdditionalLemmas.Lego
