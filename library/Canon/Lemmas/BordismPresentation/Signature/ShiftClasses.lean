/-
Tame classes of the componentwise-signature bordism bicategory.
-/
import Canon.Bordism.SignatureBicategory
import Canon.Lemmas.BordismPresentation.Signature.Reached
import Canon.Lemmas.BordismPresentation.Signature.Shift.Exact

/-!
# Tame classes

A bordism with corners is tame when at most one of its components avoids both ends: then every
diffeomorphism which respects the collars keeps every component.  The factors of a tame gluing
are tame.  The cells of a model in a componentwise-signature bordism bicategory lie over one
class when their classes of bordisms agree, and are tame when their classes are.

## Main definitions

* `BordismPresentation.Signature.IsTame X`.
* `BordismPresentation.Signature.SameClass ψ`, `BordismPresentation.Signature.TameClass ψ`.

## Main results

* `BordismPresentation.Signature.IsTame.of_isReached`, `IsTame.of_equiv`.
* `BordismPresentation.Signature.IsTame.of_vertical_left`, `…_right`, `of_horizontal_left`,
  `…_right`: the factors.
* `BordismPresentation.Signature.IsTame.mem_connectedComponent`: components stay.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

universe u

namespace BordismPresentation.Signature

open BordismB BordismB.TwoBordism

section Tame

variable {m : ℕ} {M N P : ClosedOrientedManifold m} {S T U : BordismB M N}

/-- The component of `w` avoids the source and the target. -/
def IsFloating (X : TwoBordism S T) (w : X.carrier) : Prop :=
  ∀ q ∈ X.endPoints, q ∉ connectedComponent w

/-- At most one component avoids the source and the target. -/
def IsTame (X : TwoBordism S T) : Prop :=
  ∀ v w, IsFloating X v → IsFloating X w → w ∈ connectedComponent v

/-- A reached bordism is tame. -/
theorem IsTame.of_isReached {X : TwoBordism S T} (h : IsReached X) : IsTame X := fun v _ hv _ =>
  ((X.isReached_iff.1 h v).elim fun q hq => hv q hq.1 hq.2).elim

/-- A connected bordism is tame. -/
theorem IsTame.of_preconnectedSpace (X : TwoBordism S T) [PreconnectedSpace X.carrier] :
    IsTame X := fun v w _ _ => by
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  exact mem_univ w

/-- A bordism equivalent to a tame one is tame. -/
theorem IsTame.of_equiv {X Y : TwoBordism S T} (hX : IsTame X) (h : X.Equiv Y) : IsTame Y := by
  obtain ⟨ψ, -, ε, hε, hs, ht, -, -⟩ := h
  have h0 : (Manifold.halfLineMk 0).1 0 < ε :=
    ((halfLine_coord_eq_zero_iff _).2 rfl).trans_lt hε
  have key : ∀ v, IsFloating Y v → IsFloating X (ψ.symm v) := by
    intro v hv q hq hqv
    refine hv (ψ q) ?_ (by
      simpa using ψ.continuous.image_connectedComponent_subset _ ⟨q, hqv, rfl⟩)
    rcases hq with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact Or.inl ⟨p, (hs _ h0).symm⟩
    · exact Or.inr ⟨p, (ht _ h0).symm⟩
  intro v w hv hw
  simpa using ψ.continuous.image_connectedComponent_subset _
    ⟨_, hX _ _ (key v hv) (key w hw), rfl⟩

/-- Components which avoid the ends of a gluing's factor and the seam avoid those of the
gluing. -/
theorem mem_connectedComponent_of_floating {A B X F : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace X] [CompactSpace A] [CompactSpace B] [T2Space X]
    [LocallyConnectedSpace A] {a : F → A} {b : F → B} {j₁ : A → X} {j₂ : B → X}
    (h₁ : Continuous j₁) (h₂ : Continuous j₂) (hi₁ : Injective j₁)
    (hcover : range j₁ ∪ range j₂ = univ)
    (heq : ∀ p q, j₁ p = j₂ q → ∃ y, p = a y ∧ q = b y) {P : Set A} {Q : Set B} {E : Set X}
    (hE : E ⊆ j₁ '' P ∪ j₂ '' Q)
    (hX : ∀ v w, (∀ q ∈ E, q ∉ connectedComponent v) → (∀ q ∈ E, q ∉ connectedComponent w) →
      w ∈ connectedComponent v) {v w : A} (hv : ∀ q ∈ P ∪ range a, q ∉ connectedComponent v)
    (hw : ∀ q ∈ P ∪ range a, q ∉ connectedComponent w) : w ∈ connectedComponent v := by
  have key : ∀ u, (∀ q ∈ P ∪ range a, q ∉ connectedComponent u) →
      ∀ q ∈ E, q ∉ connectedComponent (j₁ u) := by
    intro u hu q hq hqu
    obtain ⟨p, hp, rfl⟩ := connectedComponent_subset_image h₁ h₂ hi₁ hcover heq u
      (fun y => hu _ (Or.inr (mem_range_self y))) hqu
    rcases hE hq with ⟨p', hp', h⟩ | ⟨q', -, h⟩
    · exact hu p' (Or.inl hp') (hi₁ h ▸ hp)
    · obtain ⟨y, hy, -⟩ := heq p q' h.symm
      exact hu p (Or.inr ⟨y, hy.symm⟩) hp
  obtain ⟨p, hp, h⟩ := connectedComponent_subset_image h₁ h₂ hi₁ hcover heq v
    (fun y => hv _ (Or.inr (mem_range_self y))) (hX _ _ (key v hv) (key w hw))
  exact hi₁ h ▸ hp

section Vertical

variable {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {X : TwoBordism S U}
  {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}

/-- The first factor of a tame vertical gluing is tame. -/
theorem IsTame.of_vertical_left (h : IsVerticalGluing W₁ W₂ X j₁ j₂) (hX : IsTame X) :
    IsTame W₁ := by
  obtain ⟨⟨⟨hj₁, hj₂⟩, ⟨hi₁, hi₂⟩, ⟨hcov, heq⟩, -⟩, -⟩ := id h
  intro v w hv hw
  have hsub : W₁.endPoints ∪ range (fun p => W₁.targetCollar (Manifold.halfLineMk 0, p)) ⊆
      W₁.endPoints := union_subset Subset.rfl subset_union_right
  exact mem_connectedComponent_of_floating hj₁ hj₂ hi₁ hcov (fun p q => (heq p q).1)
    h.endPoints_subset hX (fun q hq => hv q (hsub hq)) (fun q hq => hw q (hsub hq))

/-- The second factor of a tame vertical gluing is tame. -/
theorem IsTame.of_vertical_right (h : IsVerticalGluing W₁ W₂ X j₁ j₂) (hX : IsTame X) :
    IsTame W₂ := by
  obtain ⟨⟨⟨hj₁, hj₂⟩, ⟨hi₁, hi₂⟩, ⟨hcov, heq⟩, -⟩, -⟩ := id h
  intro v w hv hw
  have hsub : W₂.endPoints ∪ range (fun p => W₂.sourceCollar (Manifold.halfLineMk 0, p)) ⊆
      W₂.endPoints := union_subset Subset.rfl subset_union_left
  exact mem_connectedComponent_of_floating (j₁ := j₂) (j₂ := j₁) hj₂ hj₁ hi₂
    ((union_comm _ _).trans hcov)
    (fun p q e => ((heq q p).1 e.symm).imp fun _ => And.symm)
    (h.endPoints_subset.trans (union_comm _ _).le) hX (fun q hq => hv q (hsub hq))
    (fun q hq => hw q (hsub hq))

end Vertical

section Horizontal

variable {S' T' : BordismB N P} {A B : BordismB M P} {W : TwoBordism S T}
  {W' : TwoBordism S' T'} {X : TwoBordism A B} {a₁ : S.carrier → A.carrier}
  {a₂ : S'.carrier → A.carrier} {b₁ : T.carrier → B.carrier} {b₂ : T'.carrier → B.carrier}
  {j : W.carrier → X.carrier} {j' : W'.carrier → X.carrier}

/-- The first factor of a tame horizontal gluing is tame. -/
theorem IsTame.of_horizontal_left (h : IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j')
    (hX : IsTame X) : IsTame W := by
  obtain ⟨-, -, ⟨⟨hj, hj'⟩, ⟨hi, hi'⟩, ⟨hcov, heq⟩, -⟩, -⟩ := id h
  intro v w hv hw
  have key : ∀ u, IsFloating W u →
      ∀ q ∈ W.endPoints ∪ range (fun c => W.outCollar (Manifold.halfLineMk 0, c)),
        q ∉ connectedComponent u := by
    rintro u hu q (hq | ⟨c, rfl⟩) hqu
    · exact hu q hq hqu
    · obtain ⟨e, he, hec⟩ := W.exists_endPoints_mem_outCollar c
      exact hu e he (connectedComponent_eq hqu ▸ hec)
  exact mem_connectedComponent_of_floating hj hj' hi hcov (fun p q => (heq p q).1)
    h.endPoints_subset hX (key v hv) (key w hw)

/-- The second factor of a tame horizontal gluing is tame. -/
theorem IsTame.of_horizontal_right (h : IsHorizontalGluing W W' X a₁ a₂ b₁ b₂ j j')
    (hX : IsTame X) : IsTame W' := by
  obtain ⟨-, -, ⟨⟨hj, hj'⟩, ⟨hi, hi'⟩, ⟨hcov, heq⟩, -⟩, -⟩ := id h
  intro v w hv hw
  have key : ∀ u, IsFloating W' u →
      ∀ q ∈ W'.endPoints ∪ range (fun c => W'.inCollar (Manifold.halfLineMk 0, c)),
        q ∉ connectedComponent u := by
    rintro u hu q (hq | ⟨c, rfl⟩) hqu
    · exact hu q hq hqu
    · obtain ⟨e, he, hec⟩ := W'.exists_endPoints_mem_inCollar c
      exact hu e he (connectedComponent_eq hqu ▸ hec)
  exact mem_connectedComponent_of_floating (j₁ := j') (j₂ := j) hj' hj hi'
    ((union_comm _ _).trans hcov)
    (fun p q e => ((heq q p).1 e.symm).imp fun _ => And.symm)
    (h.endPoints_subset.trans (union_comm _ _).le) hX (key v hv) (key w hw)

end Horizontal

/-- **Components of tame bordisms stay**: homeomorphisms of tame bordisms which agree on the
ends send every point into one component. -/
theorem IsTame.mem_connectedComponent {X Y : TwoBordism S T} (hX : IsTame X)
    (ψ ψ' : X.carrier ≃ₜ Y.carrier) (hends : ∀ q ∈ X.endPoints, ψ q = ψ' q) (p : X.carrier) :
    ψ' p ∈ connectedComponent (ψ p) := by
  by_cases hp : ∃ q ∈ X.endPoints, q ∈ connectedComponent p
  · obtain ⟨q, hq, hqp⟩ := hp
    have h₁ : ψ q ∈ connectedComponent (ψ p) :=
      ψ.continuous.image_connectedComponent_subset p (mem_image_of_mem ψ hqp)
    have h₂ : ψ' q ∈ connectedComponent (ψ' p) :=
      ψ'.continuous.image_connectedComponent_subset p (mem_image_of_mem ψ' hqp)
    rw [connectedComponent_eq h₁, hends q hq, ← connectedComponent_eq h₂]
    exact _root_.mem_connectedComponent
  push Not at hp
  have hfl : IsFloating X (ψ.symm (ψ' p)) := by
    intro q hq hqs
    have h₂ : ψ' q ∈ connectedComponent (ψ' p) := by
      rw [← hends q hq]
      simpa using ψ.continuous.image_connectedComponent_subset _ ⟨q, hqs, rfl⟩
    have h₃ := ψ'.symm.continuous.image_connectedComponent_subset _ ⟨_, h₂, rfl⟩
    rw [ψ'.symm_apply_apply, ψ'.symm_apply_apply] at h₃
    exact hp q hq h₃
  have := ψ.continuous.image_connectedComponent_subset p ⟨_, hX p _ hp hfl, rfl⟩
  rwa [ψ.apply_symm_apply] at this

end Tame

section Cells

open CategoryTheory CategoryTheory.Bicategory

variable {P : SymmetricMonoidalPresentation.{u}}
  {B : Bordism.ComponentwiseSignatureBordismBicategory}

/-- Cells of the model lie over one class when their classes of bordisms agree. -/
def SameClass (ψ : P.Model B.toSymMonBicat) : CellRel ψ := fun _ _ _ _ α α' =>
  (B.hom₂ α).bordismClass = (B.hom₂ α').bordismClass

/-- A cell of the model is tame when its class has a tame representative. -/
def TameClass (ψ : P.Model B.toSymMonBicat) : CellPred ψ := fun _ _ _ _ α =>
  ∃ X, TwoBordism.Class.mk X = (B.hom₂ α).bordismClass ∧ IsTame X

end Cells

end BordismPresentation.Signature
