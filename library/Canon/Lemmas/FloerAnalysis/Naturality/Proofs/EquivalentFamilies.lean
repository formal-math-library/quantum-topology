/-
Equivalent families of attaching circles are those that bound in the same handlebody.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.StageVertex
import Canon.Lemmas.FurtherProofs.FloerNaturality.SurfaceRelations.Proofs.OneSide

/-!
# Equivalent families and handlebodies

Two families of attaching circles are equivalent when they bound in the same compression body, and
by the lemma on handleslides this is the relation of isotopies and handleslides.  On the surface of
an embedded diagram a family of attaching circles is joined to the upper circles by isotopies and
handleslides off the basepoint exactly when its circles bound singular discs in the upper
handlebody, and the same holds for the lower circles.

## Main results

* `FloerAnalysis.areEquivalentFamilies_lower_iff`, `FloerAnalysis.areEquivalentFamilies_upper_iff`.
-/

open Set Function HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis

open MOV

variable {X : BasedThreeManifold}

namespace MOV.Stage

variable {A : Stage X.toClosed}

/-- Equivalent families bound together. -/
theorem BoundsIn.of_areEquivalentFamilies {n : ℕ} {a b : Fin n → Circle → A.diagram.Surface}
    {z : A.diagram.Surface} {T : Set X.carrier} (hT : ∀ x, A.map x ∈ T)
    (h : AreEquivalentFamilies z a b) (ha : A.BoundsIn T a) : A.BoundsIn T b := by
  induction h with
  | refl => exact ha
  | tail _ hs ih =>
    obtain h | ⟨δ, h, h'⟩ := hs
    · exact ih.of_isotopy (fun x _ => hT x) h
    · exact (ih.of_handleslide hT h).of_isotopy (fun x _ => hT x) h'

/-- Attaching circles are equivalent to some that bound on one side exactly when they bound
singular discs on that side. -/
theorem areEquivalentFamilies_iff (hside : IsSide A.side)
    {a b : Fin A.diagram.d → Circle → A.diagram.Surface} (ha : IsSystem (range A.diagram.w) a)
    (hb : IsSystem (range A.diagram.w) b) {T : Set X.carrier}
    (hT : T = closure A.side ∨ T = A.sideᶜ) (h : A.BoundsIn T a) (m : Fin A.diagram.k) :
    AreEquivalentFamilies (A.diagram.w m) a b ↔ ∀ i, BoundsDiscIn T (A.map ∘ b i) := by
  have he := fun i => A.placed.isEmbedding.comp (hb.isSmoothEmbedding i).isEmbedding
  constructor
  · intro hab i
    have hT' : ∀ x, A.map x ∈ T := fun x => by
      obtain rfl | rfl := hT
      exacts [(A.map_mem x).1, (A.map_mem x).2]
    obtain ⟨F, hF, hFT, hFe⟩ := h.of_areEquivalentFamilies hT' hab i _ (he i) (range_comp _ _)
    exact ⟨⟨F, hF⟩, range_subset_iff.2 hFT, hFe⟩
  · intro hF
    have hb' : A.BoundsIn T b := fun i => by
      obtain ⟨F, hFT, hFe⟩ := hF i
      exact .of_disc (he i) (range_comp _ _) F.continuous (range_subset_iff.1 hFT) hFe
    refine (FurtherProofs.FloerNaturality.areEquivalent_of_boundsIn hside ha hb ?_ m).1
    obtain rfl | rfl := hT
    exacts [.inl ⟨h, hb'⟩, .inr ⟨h, hb'⟩]

end MOV.Stage

variable (D : AnalyticDiagram X.orientation) {γ : Fin (D.genus + 1 - 1) → Circle → D.Surface}

/-- **Families equivalent to the lower circles.**  A family of attaching circles off the basepoint
is equivalent to the lower circles exactly when it bounds in the lower handlebody. -/
theorem areEquivalentFamilies_lower_iff (hγ : IsSystem {D.basepoint} γ) :
    AreEquivalentFamilies D.basepoint D.lower γ ↔
      ∀ i, BoundsDiscIn D.lowerBody (D.inclusion ∘ γ i) := by
  obtain hd | hd := (D.genus + 1 - 1).eq_zero_or_pos
  · have : IsEmpty (Fin (D.genus + 1 - 1)) := by rw [hd]; infer_instance
    rw [Subsingleton.elim γ D.lower]
    exact ⟨fun _ => isEmptyElim, fun _ => .refl⟩
  let A : Stage X.toClosed :=
    Stage.ofDiagram (D := AnalyticBridge.pointed D hd) (ι := D.inclusion) rfl D.isDiagram
  have hs : IsSide A.side := Stage.isSide_ofDiagram (M := X.toClosed)
    (D := AnalyticBridge.pointed D hd) (ι := D.inclusion) rfl D.isDiagram
  have hw : range A.diagram.w = {D.basepoint} := range_const (ι := Fin 1)
  have hT : closure A.side = D.lowerBody :=
    (closure_interior_fst D.isDiagram.complexStructure.isHeegaardSplitting).1
  have ha := isSystem_lower (D := A.diagram) (z := ∅) rfl fun _ => disjoint_empty _
  rw [union_empty] at ha
  exact Stage.areEquivalentFamilies_iff hs ha (hw ▸ hγ) (.inl hT.symm) (hT ▸ A.boundsIn_lower)
    (⟨0, one_pos⟩ : Fin 1)

/-- **Families equivalent to the upper circles.**  A family of attaching circles off the basepoint
is equivalent to the upper circles exactly when it bounds in the upper handlebody. -/
theorem areEquivalentFamilies_upper_iff (hγ : IsSystem {D.basepoint} γ) :
    AreEquivalentFamilies D.basepoint D.upper γ ↔
      ∀ i, BoundsDiscIn D.upperBody (D.inclusion ∘ γ i) := by
  obtain hd | hd := (D.genus + 1 - 1).eq_zero_or_pos
  · have : IsEmpty (Fin (D.genus + 1 - 1)) := by rw [hd]; infer_instance
    rw [Subsingleton.elim γ D.upper]
    exact ⟨fun _ => isEmptyElim, fun _ => .refl⟩
  let A : Stage X.toClosed :=
    Stage.ofDiagram (D := AnalyticBridge.pointed D hd) (ι := D.inclusion) rfl D.isDiagram
  have hs : IsSide A.side := Stage.isSide_ofDiagram (M := X.toClosed)
    (D := AnalyticBridge.pointed D hd) (ι := D.inclusion) rfl D.isDiagram
  have hw : range A.diagram.w = {D.basepoint} := range_const (ι := Fin 1)
  have hT : A.sideᶜ = D.upperBody := by
    show (interior D.lowerBody)ᶜ = _
    rw [interior_fst_eq D.isDiagram.complexStructure.isHeegaardSplitting, compl_compl]
  have ha := isSystem_upper (D := A.diagram) (z := ∅) rfl fun _ => disjoint_empty _
  rw [union_empty] at ha
  exact Stage.areEquivalentFamilies_iff hs ha (hw ▸ hγ) (.inr hT.symm) (hT ▸ A.boundsIn_upper)
    (⟨0, one_pos⟩ : Fin 1)

end FloerAnalysis
