/-
Figures beside straight lines on the two sides of a plane.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.MemberGraph
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.Juxtaposed

/-!
# Figures on two sides

A diagram of straight lines over a centred boundary and a figure off them can be cut into a
closed part and the lines.  So two such figures, one in `y < c` and one in `y > c`, are shown
together beside the lines, and the value is the composite of their values.

## Main results

* `FieldTheoryResults.Orbifold.mem_support_beside`: the support of such a diagram.
* `FieldTheoryResults.Orbifold.exists_partDiagram`: a closed part beside lines.
* `FieldTheoryResults.Orbifold.exists_joinedBeside`: the two sides together.
-/

open CategoryTheory MonoidalCategory Set Filter Topology RibbonGraphB RibbonGraphB.Diagram
open scoped ContDiff

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C]

/-- Lines over a union of points are the lines over the parts. -/
theorem cylinder_eq_sup {X A A' : Boundary C} (h : X.pts = A.pts ∪ A'.pts) :
    X.cylinder = A.cylinder ⊔ A'.cylinder := by
  refine Prod.ext (Set.ext fun z => ?_) (union_empty _).symm
  simp only [Boundary.cylinder, h, Prod.fst_sup, sup_eq_union, mem_union, mem_ofPred_eq,
    or_and_right, exists_or]

omit [Category.{v} C] in
/-- A part of the points of a boundary is a boundary, centred with it. -/
theorem exists_subBoundary (X : Boundary C) (S : Set ((ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) :
    ∃ A : Boundary C, A.pts = X.pts ∩ S ∧ (X.IsCentred → A.IsCentred) :=
  ⟨{  pts := X.pts ∩ S
      finite := X.finite.inter_of_left S
      mem_openSquare := fun a ha => X.mem_openSquare a ha.1
      framing_ne_zero := fun a ha => X.framing_ne_zero a ha.1
      position_injective := fun a ha b hb => X.position_injective a ha.1 b hb.1 }, rfl,
    fun h a ha => h a ha.1⟩

variable [MonoidalCategory C] [RightRigidCategory C]

/-- A point of a diagram of a figure and straight lines is in the figure or over a line. -/
theorem mem_support_beside {A B E : Boundary C} {D : Diagram A B} {T : Figure C}
    {K : Set (ℝ × ℝ × ℝ)} (hT : LiesIn T K) (hD : D.figure = T ⊔ E.cylinder) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ D.support) : p ∈ K ∨ (p.1, p.2.1) ∈ Prod.fst '' E.pts := by
  rcases hp with hp | hp
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
    have hz : (D.strand r s, (1 * outward (D.graph.dir r)) • deriv (D.strand r) s,
        (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s, D.colouring.ribbon r) ∈
          D.figure.1 := ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [hD] at hz
    rcases hz with hz | ⟨a, ha, t, -, x, -, y, -, w, e⟩
    · exact Or.inl (hT.1 _ hz)
    · refine Or.inr ⟨a, ha, ?_⟩
      have e₁ : D.strand r s = (a.1.1, a.1.2, t) := congrArg Prod.fst e
      rw [e₁]
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    have hz : ((fun p : unitSquare => D.plaque c p), Arrow.mk (D.colouring.coupon c)) ∈
        D.figure.2 := ⟨c, rfl⟩
    rw [hD] at hz
    exact Or.inl (hT.2 _ (hz.resolve_right fun h => h) ⟨q, hq⟩)

/-- The figure beside lines is drawn by a diagram without free ends. -/
theorem exists_closedBeside {A : Boundary C} {D : Diagram A A} {T : Figure C}
    {K : Set (ℝ × ℝ × ℝ)} (hK : IsCompact K) (hKo : K ⊆ openCube)
    (hKA : ∀ p ∈ K, (p.1, p.2.1) ∉ Prod.fst '' A.pts) (hT : LiesIn T K)
    (hD : D.figure = T ⊔ A.cylinder) :
    ∃ D₀ : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      D₀.figure = T ∧ D₀.support ⊆ K := by
  refine exists_closedPartDiagram hD hK.isClosed
    (K' := (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) ⁻¹' (Prod.fst '' A.pts))
    ((A.finite.image _).isClosed.preimage (by fun_prop))
    (disjoint_left.2 fun p hp hp' => hKA p hp hp') hKo hT ?_ rfl
  rintro _ ⟨a, ha, t, -, x, -, y, -, w, rfl⟩
  exact ⟨a, ha, rfl⟩

/-- **A closed part beside lines.** -/
theorem exists_partDiagram (A : Boundary C)
    (D₀ : Diagram (Boundary.empty : Boundary C) Boundary.empty) {K : Set (ℝ × ℝ × ℝ)}
    (hK : D₀.support ⊆ K) (hKA : ∀ p ∈ K, (p.1, p.2.1) ∉ Prod.fst '' A.pts) :
    ∃ D : Diagram A A, D.figure = D₀.figure ⊔ A.cylinder := by
  have hd : Disjoint D₀.support A.cylinderDiagram.support := disjoint_left.2 fun p hp hp' => by
    rcases mem_support_beside (T := (∅, ∅)) (K := ∅) ⟨fun z h => h.elim, fun w h => h.elim⟩
      (A.figure_cylinderDiagram.trans (bot_sup_eq _).symm) hp' with h | h
    · exact h
    · exact hKA p (hK hp) h
  have he : A.pts = (Boundary.empty : Boundary C).pts ∪ A.pts := (empty_union _).symm
  exact ⟨D₀.union A.cylinderDiagram hd he he,
    by rw [figure_union, A.figure_cylinderDiagram]⟩

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ)

include hθ in
/-- **Two sides together.**  Figures in `y < c` and in `y > c` beside the lines of a centred
boundary off the plane `y = c` are shown together, with the composite of their values as value. -/
theorem exists_joinedBeside {X : Boundary C} (hX : X.IsCentred) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (hXc : ∀ a ∈ X.pts, a.1.2 ≠ c) {T₁ T₂ : Figure C} {K₁ K₂ : Set (ℝ × ℝ × ℝ)}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hK₁o : K₁ ⊆ openCube) (hK₂o : K₂ ⊆ openCube)
    (hK₁c : ∀ p ∈ K₁, p.2.1 < c) (hK₂c : ∀ p ∈ K₂, c < p.2.1)
    (hK₁X : ∀ p ∈ K₁, (p.1, p.2.1) ∉ Prod.fst '' X.pts)
    (hK₂X : ∀ p ∈ K₂, (p.1, p.2.1) ∉ Prod.fst '' X.pts)
    (hT₁ : LiesIn T₁ K₁) (hT₂ : LiesIn T₂ K₂) (D₁ D₂ : Diagram X X)
    (hD₁ : D₁.figure = T₁ ⊔ X.cylinder) (hD₂ : D₂.figure = T₂ ⊔ X.cylinder) :
    ∃ D : Diagram X X, D.figure = T₁ ⊔ T₂ ⊔ X.cylinder ∧
      D.presentedVal hθ hX hX = D₁.presentedVal hθ hX hX ≫ D₂.presentedVal hθ hX hX := by
  obtain ⟨A, hAp, hA⟩ := exists_subBoundary X {a | a.1.2 < c}
  obtain ⟨A', hA'p, hA'⟩ := exists_subBoundary X {a | c < a.1.2}
  have hA := hA hX
  have hA' := hA' hX
  have hXp : X.pts = A.pts ∪ A'.pts := by
    rw [hAp, hA'p]
    ext a
    exact ⟨fun ha => (lt_or_gt_of_ne (hXc a ha)).imp (And.intro ha) (And.intro ha),
      fun ha => ha.elim And.left And.left⟩
  have hsub : A.pts ⊆ X.pts ∧ A'.pts ⊆ X.pts := by
    rw [hXp]
    exact ⟨subset_union_left, subset_union_right⟩
  obtain ⟨C₁, hC₁, hC₁K⟩ := exists_closedBeside hK₁ hK₁o hK₁X hT₁ hD₁
  obtain ⟨C₂, hC₂, hC₂K⟩ := exists_closedBeside hK₂ hK₂o hK₂X hT₂ hD₂
  obtain ⟨L, hL⟩ := exists_partDiagram A C₁ hC₁K fun p hp h =>
    hK₁X p hp (image_mono hsub.1 h)
  obtain ⟨R, hR⟩ := exists_partDiagram A' C₂ hC₂K fun p hp h =>
    hK₂X p hp (image_mono hsub.2 h)
  rw [hC₁] at hL
  rw [hC₂] at hR
  have hlo : ∀ {T : Figure C} {K : Set (ℝ × ℝ × ℝ)}, LiesIn T K → (∀ p ∈ K, p.2.1 < c) →
      ∀ D : Diagram A A, D.figure = T ⊔ A.cylinder → ∀ p ∈ D.support, p.2.1 < c := by
    intro T K hT hK D hD p hp
    rcases mem_support_beside hT hD hp with h | ⟨a, ha, e⟩
    · exact hK p h
    · rw [show p.2.1 = a.1.2 by rw [e]]
      exact (hAp.subset ha).2
  have hhi : ∀ {T : Figure C} {K : Set (ℝ × ℝ × ℝ)}, LiesIn T K → (∀ p ∈ K, c < p.2.1) →
      ∀ D : Diagram A' A', D.figure = T ⊔ A'.cylinder → ∀ p ∈ D.support, c < p.2.1 := by
    intro T K hT hK D hD p hp
    rcases mem_support_beside hT hD hp with h | ⟨a, ha, e⟩
    · exact hK p h
    · rw [show p.2.1 = a.1.2 by rw [e]]
      exact (hA'p.subset ha).2
  have hbot : LiesIn (⊥ : Figure C) ∅ := ⟨fun z h => h.elim, fun w h => h.elim⟩
  have hcA : A.cylinderDiagram.figure = (⊥ : Figure C) ⊔ A.cylinder :=
    A.figure_cylinderDiagram.trans (bot_sup_eq _).symm
  have hcA' : A'.cylinderDiagram.figure = (⊥ : Figure C) ⊔ A'.cylinder :=
    A'.figure_cylinderDiagram.trans (bot_sup_eq _).symm
  have hL' := hlo hT₁ hK₁c L hL
  have hR' := hhi hT₂ hK₂c R hR
  have hA₀ := hlo hbot (fun p h => h.elim) _ hcA
  have hA'₀ := hhi hbot (fun p h => h.elim) _ hcA'
  obtain ⟨D, hwX, hwY, hD, hv⟩ := exists_juxtaposed hθ hA hA hA' hA' hX hX hXp hXp hc0 hc1 L R
    hL' hR'
  obtain ⟨E₁, _, _, hE₁, hv₁⟩ := exists_juxtaposed hθ hA hA hA' hA' hX hX hXp hXp hc0 hc1 L
    A'.cylinderDiagram hL' hA'₀
  obtain ⟨E₂, _, _, hE₂, hv₂⟩ := exists_juxtaposed hθ hA hA hA' hA' hX hX hXp hXp hc0 hc1
    A.cylinderDiagram R hA₀ hR'
  have hcyl := cylinder_eq_sup hXp
  refine ⟨D, by rw [hD, hL, hR, hcyl]; ac_rfl, ?_⟩
  rw [presentedVal_eq_of_figure_eq hθ hX hX (D := D₁) (D' := E₁)
      (by rw [hE₁, hL, hcA', hD₁, hcyl, bot_sup_eq]; ac_rfl),
    presentedVal_eq_of_figure_eq hθ hX hX (D := D₂) (D' := E₂)
      (by rw [hE₂, hR, hcA, hD₂, hcyl, bot_sup_eq]; ac_rfl), hv, hv₁, hv₂,
    (isCentredEvaluation_presentedVal hθ).vertical hA A.isVertical_cylinderDiagram,
    (isCentredEvaluation_presentedVal hθ).vertical hA' A'.isVertical_cylinderDiagram]
  simp [MonoidalCategory.tensorHom_def]

end FieldTheoryResults.Orbifold

end
