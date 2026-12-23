/-
Steps of the two families of a numbered diagram give moves which keep the numbers.
-/
import Canon.Lemmas.FloerAnalysis.BP.FamilyMoves
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Axes

/-!
# Numbered moves from the steps of families

Chains of isotopies and handleslides of the two families off all numbered points lead, through
diagrams on the same surface with the same numbered points, to the diagram of any crossing pair
of families in which they end.

## Main definitions

* `FloerAnalysis.Link.LinkPointed.swap`: the numbered diagram with the two families exchanged.

## Main results

* `FloerAnalysis.Link.LinkPointed.exists_moves_withFamilies`.
-/

open Set Function Relation
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link.LinkPointed

open INV (IsPointedFamily IsFamilyStepOff)
open HeegaardFloer.CurveFamily (Crosses)

variable {k : ℕ}

/-- The numbered diagram with the two families exchanged. -/
abbrev swap (P : LinkPointed k) : LinkPointed k :=
  ⟨BP.swap P.D, P.w, P.z, P.w_injective, P.range_w⟩

/-- An isotopy or a handleslide which keeps the numbers. -/
def IsSurfaceMove (P Q : LinkPointed k) : Prop :=
  P.IsIsotopic Q ∨ P.IsHandleslide Q

/-- A surface move is a move. -/
theorem IsSurfaceMove.isMove {P Q : LinkPointed k} (h : P.IsSurfaceMove Q) : P.IsMove Q :=
  h.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inl)

/-- Exchanging the families keeps surface moves. -/
theorem IsSurfaceMove.swap {P Q : LinkPointed k} (h : P.IsSurfaceMove Q) :
    P.swap.IsSurfaceMove Q.swap := by
  rcases h with ⟨e, hm, hl, hu⟩ | ⟨e, hm, hs⟩
  · exact Or.inl ⟨e, hm, hu, hl⟩
  · exact Or.inr ⟨e, hm, hs.symm⟩

variable (P : LinkPointed k)

/-- Steps of the lower circles lift to surface moves up to isotopy of the upper circles. -/
private theorem exists_moves_lower (hZ : BP.IsFurtherPoints P.D (range P.z))
    {a : Fin P.D.d → Circle → P.D.Surface}
    (h : ReflTransGen (IsFamilyStepOff P.D.w (range P.z)) P.D.lower a) :
    IsPointedFamily P.D.w a ∧ Disjoint (range P.z) (⋃ i, range (a i)) ∧
      ∀ (ha : IsPointedFamily P.D.w a) (b : Fin P.D.d → Circle → P.D.Surface)
        (hb : IsPointedFamily P.D.w b) (hx : Crosses a b),
        IsSmoothCircleIsotopy (range P.D.w ∪ range P.z) P.D.upper b →
          ReflTransGen IsSurfaceMove P (P.withFamilies ha hb hx) := by
  induction h with
  | refl =>
    have hd : Disjoint (range P.z) (⋃ i, range (P.D.lower i)) :=
      hZ.disjoint.mono_right fun _ hx => Or.inl (Or.inl hx)
    exact ⟨INV.isPointedFamily_lower P.D, hd, fun ha b hb hx hiso => .single (Or.inl
      ⟨Diffeomorph.refl 𝓘(ℂ) P.D.Surface ∞, fun _ => ⟨rfl, rfl⟩,
        BP.isSmoothCircleIsotopy_still_family ha hd, hiso⟩)⟩
  | @tail c c' _ hs ih =>
    obtain ⟨hcp, hcd, ih⟩ := ih
    have hd' := BP.disjoint_of_familyStep hs hcd
    refine ⟨hs.2.1, hd', fun ha b hb hx hiso => ?_⟩
    obtain ⟨b₂, hb₂, hx₂, hx₂', hiso₂⟩ := BP.exists_upper_translate hZ hcp hs.2.1
    have h₁ : IsSurfaceMove (P.withFamilies hcp hb₂ hx₂) (P.withFamilies ha hb₂ hx₂') := by
      rcases hs.2.2 with hi | hsl
      · exact Or.inl ⟨Diffeomorph.refl 𝓘(ℂ) P.D.Surface ∞, fun _ => ⟨rfl, rfl⟩, hi,
          BP.isSmoothCircleIsotopy_still_family hb₂ (BP.disjoint_of_isotopy hiso₂)⟩
      · exact Or.inr ⟨Diffeomorph.refl 𝓘(ℂ) P.D.Surface ∞, fun _ => ⟨rfl, rfl⟩,
          Or.inr ⟨rfl, hsl⟩⟩
    exact ((ih hcp b₂ hb₂ hx₂ hiso₂).tail h₁).tail (Or.inl
      ⟨Diffeomorph.refl 𝓘(ℂ) P.D.Surface ∞, fun _ => ⟨rfl, rfl⟩,
        BP.isSmoothCircleIsotopy_still_family ha hd',
        MOV.isSmoothCircleIsotopy_trans (MOV.isSmoothCircleIsotopy_symm hiso₂) hiso⟩)

/-- **Numbered moves from steps.**  Chains of steps of both families off all numbered points to a
crossing pair lead to the diagram of the pair by isotopies and handleslides which keep the
numbers. -/
theorem exists_moves_withFamilies (hZ : BP.IsFurtherPoints P.D (range P.z))
    {a b : Fin P.D.d → Circle → P.D.Surface}
    (hla : ReflTransGen (IsFamilyStepOff P.D.w (range P.z)) P.D.lower a)
    (hub : ReflTransGen (IsFamilyStepOff P.D.w (range P.z)) P.D.upper b)
    (ha : IsPointedFamily P.D.w a) (hb : IsPointedFamily P.D.w b) (hx : Crosses a b) :
    ReflTransGen IsSurfaceMove P (P.withFamilies ha hb hx) := by
  obtain ⟨-, had, hlift⟩ := P.exists_moves_lower hZ hla
  obtain ⟨b₂, hb₂, hx₂, -, hiso₂⟩ := BP.exists_upper_translate hZ ha ha
  set P₁ := P.withFamilies ha hb₂ hx₂
  have h₁ : ReflTransGen IsSurfaceMove P P₁ := hlift ha b₂ hb₂ hx₂ hiso₂
  have hbd : Disjoint (range P.z) (⋃ i, range (P.D.upper i)) :=
    hZ.disjoint.mono_right fun _ hx => Or.inl (Or.inr hx)
  have hZ₁ : BP.IsFurtherPoints P₁.swap.D (range P₁.swap.z) :=
    ⟨finite_range _, disjoint_union_right.2 ⟨disjoint_union_right.2
      ⟨BP.disjoint_of_isotopy hiso₂, had⟩, hZ.disjoint.mono_right subset_union_right⟩⟩
  have hstart : IsFamilyStepOff P.D.w (range P.z) b₂ P.D.upper :=
    ⟨hb₂, INV.isPointedFamily_upper P.D, Or.inl (MOV.isSmoothCircleIsotopy_symm hiso₂)⟩
  obtain ⟨-, -, hlift'⟩ := P₁.swap.exists_moves_lower hZ₁ (ReflTransGen.head hstart hub)
  have hxs : Crosses b a := fun i j s t hst => by
    have h := hx j i t s hst.symm
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at h ⊢
    intro h0
    exact h (by linarith)
  have h₂ : ReflTransGen IsSurfaceMove P₁.swap (P₁.swap.withFamilies hb ha hxs) :=
    hlift' hb a ha hxs (BP.isSmoothCircleIsotopy_still_family ha had)
  exact h₁.trans (ReflTransGen.lift swap (fun _ _ => IsSurfaceMove.swap) _ _ h₂)

end FloerAnalysis.Link.LinkPointed

end
