/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Assembly.BindingClasses
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookVertices
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.StageColourings
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.SystemColourings

/-!
# The state sum of an open book as a trace of transfer steps

In the system of a layering the classes of edges are the upper diagonals of the flips and the
classes on the binding.  So, with the labels on the binding fixed, the state sum is the closed
product over the flips of one step between colourings of two consecutive stages: a colour of a
triangle is the labels of its three sides with a state, the triangles away from a flip keep
their colours, and the tetrahedron of the flip weighs by its six labels, four states and the
dimension of its new diagonal.

## Main definitions

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.sideMiddle`: the middle of a side of a triangle of
  a stage in the manifold.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.stageColours`: the colours allowed at a triangle.
* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.flipWeight`: the weight of a flip.

## Main results

* `DefectTQFT.SurgeryHQFT.OpenBook.Layering.systemSum_system`: the sum of a layering.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.systemSum_system`: the sum of a presentation.
-/

open Set Function
open scoped Manifold ContDiff

universe w' v'

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

open TetraSystem Stages
open StateSum (TetWeights)

namespace Layering

variable {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] {U : Set Y} {μ : Y → Y}
  (L : Layering Y U μ) {f : C(Y × Icc (0 : ℝ) 1, M)} (hf : IsBookMap U μ f)

/-- The middle of the side opposite the corner `m` of a triangle of a stage, in the manifold. -/
def sideMiddle (k : ℕ) (i : Fin L.size) (m : Fin 3) : M :=
  L.stageMap hf k i (edgeMiddle (m.succAbove 0) (m.succAbove 1))

variable [T2Space M]

/-- The sides of a face are those of the triangles next to it. -/
theorem sideCentre_atFace {k : ℕ} (hk : k ≤ L.flips) {i : Fin L.size}
    {a : Fin L.flips × Fin 4} (ha : L.AtFace k i a) :
    (L.system hf).sideCentre a = L.sideMiddle hf k i := by
  funext m
  rw [sideMiddle, ← L.cellMap_atFace hf hk ha, map_edgeMiddle]
  rfl

variable {G : Type w'} [Group G] (ρ : PathDegree M G)

/-- The degree of the labels at a side: that of the side run backwards. -/
theorem colourDeg_sideMiddle (hgl : (L.system hf).IsGlued) {k : ℕ} (hk : k ≤ L.flips)
    (i : Fin L.size) (m : Fin 3) :
    colourDeg ρ (L.system hf) (L.sideMiddle hf k i m) =
      L.stageDegree hf ρ k i (m.succAbove 1) (m.succAbove 0) := by
  obtain ⟨a, ha, -⟩ := L.exists_lower k i
  rw [← L.sideCentre_atFace hf hk ha, ← L.deg_edge_atFace hf ρ hk ha]
  exact colourDeg_edgeCentre ρ (L.system hf) hgl
    (Fin.strictMono_succAbove a.2 (Fin.strictMono_succAbove m Fin.zero_lt_one))

variable {K : Type*} [Field K] {I I₀ : Type*} (gp gn : TetWeights K I I₀) (col : G → Finset I)
  (st : I → I → I → Finset I₀) (dim : I → K) (c : K) {ζ : Type*}

/-- The colours allowed at a triangle of a stage, for labels `β` at the points `e`. -/
def stageColours (e : ζ → M) (β : ζ → I) (k : ℕ) (i : Fin L.size) :
    Finset ((Fin 3 → I) × I₀) :=
  faceColours (fixColours e (fun p => col (colourDeg ρ (L.system hf) p)) β) st
    (L.sideMiddle hf k i)

open scoped Classical in
/-- The weight of a flip by the colours of its four faces. -/
def flipWeight (k : Fin L.flips) (F : Fin 4 → (Fin 3 → I) × I₀) : K :=
  if SidesAgree F then
    colourWeight gp gn (L.positive k) F * dim (pairLabel F (L.order k 0) (L.order k 2))
  else 0

open scoped Classical in
/-- **The state sum of a layering is a sum of traces**: over the labels `β` on the binding, of
the closed products of the steps of the flips. -/
theorem systemSum_system [Nonempty I] [Nonempty I₀] (hgl : (L.system hf).IsGlued) [Fintype ζ]
    {e : ζ → M} (he : Injective e)
    (hE : ∀ p, (∃ z, e z = p) ↔ p ∈ (L.system hf).edgeCentres ∧ p ∈ f '' (Uᶜ ×ˢ univ)) :
    systemSum ρ (L.system hf) gp gn col st dim c =
      c⁻¹ ^ (L.system hf).vertexPoints.card *
        ∑ β ∈ Fintype.piFinset (fun z => col (colourDeg ρ (L.system hf) (e z))),
          (∏ z, dim (β z)) *
            ∑ S ∈ (Fintype.piFinset fun k : Fin (L.flips + 1) =>
                  Fintype.piFinset fun i => L.stageColours hf ρ col st e β k i).filter
                (fun S => ∀ i, S (Fin.last L.flips) i = S 0 (L.closing i)),
              ∏ k, L.transfer (L.flipWeight gp gn dim) k (S k.castSucc) (S k.succ) := by
  have hlt : ∀ k, min (L.order k 0) (L.order k 2) < max (L.order k 0) (L.order k 2) := fun k =>
    min_lt_max.2 ((L.order k).injective.ne (by decide))
  have hdiag : ∀ k : Fin L.flips, L.diagCentre hf k =
      (L.system hf).edgeCentre k (min (L.order k 0) (L.order k 2))
        (max (L.order k 0) (L.order k 2)) := fun k => by
    rcases le_total (L.order k 0) (L.order k 2) with h | h
    · rw [min_eq_left h, max_eq_right h]
      rfl
    · rw [min_eq_right h, max_eq_left h]
      exact congrArg (L.cellMap hf k) (edgeMiddle_comm _ _)
  have hall : ∀ p, p ∈ (L.system hf).edgeCentres ↔ ∃ x, Sum.elim e (L.diagCentre hf) x = p := by
    intro p
    constructor
    · intro hp
      by_cases hb : p ∈ f '' (Uᶜ ×ˢ univ)
      · obtain ⟨z, hz⟩ := (hE p).2 ⟨hp, hb⟩
        exact ⟨.inl z, hz⟩
      · obtain ⟨t, a, b, hab, rfl⟩ := (L.system hf).mem_edgeCentres.1 hp
        obtain ⟨k, hk⟩ := L.exists_diagCentre_eq hf hgl hab hb
        exact ⟨.inr k, hk⟩
    · rintro ⟨z | k, rfl⟩
      · exact ((hE _).1 ⟨z, rfl⟩).1
      · exact (L.system hf).mem_edgeCentres.2 ⟨_, _, _, hlt k, (hdiag k).symm⟩
  have hinj : Injective (Sum.elim e (L.diagCentre hf)) :=
    he.sumElim (L.diagCentre_injective hf) fun z k h =>
      L.diagCentre_notMem hf k (h ▸ ((hE _).1 ⟨z, rfl⟩).2)
  refine (systemSum_eq_sum_colourings ρ (L.system hf) gp gn col st dim c hgl _ hinj hall).trans
    (congrArg _ (Finset.sum_congr rfl fun β _ => congrArg _ ?_))
  refine Eq.trans ?_ ((L.sum_faceColourings hf
    (fun k i => L.stageColours hf ρ col st e β k i) (fun k i a ha => ?_)
    (L.flipWeight gp gn dim)).trans (by congr!))
  · have hset : ∀ a, L.stageColours hf ρ col st e β (L.faceStage a).1 (L.faceStage a).2 =
        faceColours (fixColours e (fun p => col (colourDeg ρ (L.system hf) p)) β) st
          ((L.system hf).sideCentre a) := fun a =>
      congrArg (faceColours _ st) (L.sideCentre_atFace hf (L.stageOf_le a)
        (L.atFace_stageOf a)).symm
    refine Eq.trans ?_ (Finset.sum_filter_of_ne
      (p := fun φ => ∀ k, SidesAgree fun j => φ (k, j)) fun φ _ hne k => ?_)
    · refine Finset.sum_congr ?_ fun φ hφ => ?_
      · ext φ
        constructor
        · intro h
          obtain ⟨h₁, h₂, h₃⟩ := Finset.mem_filter.1 h
          exact Finset.mem_filter.2 ⟨Finset.mem_filter.2
            ⟨Fintype.mem_piFinset.2 fun a => (hset a).symm ▸ Fintype.mem_piFinset.1 h₁ a,
              fun a => (h₂ a _ rfl).symm⟩, h₃⟩
        · intro h
          obtain ⟨h', h₃⟩ := Finset.mem_filter.1 h
          obtain ⟨h₁, h₂⟩ := Finset.mem_filter.1 h'
          refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun a =>
            hset a ▸ Fintype.mem_piFinset.1 h₁ a, fun a b hab => ?_, h₃⟩
          obtain rfl := Option.some.inj hab
          exact (h₂ a).symm
      · obtain ⟨hφ', hφ₂⟩ := Finset.mem_filter.1 hφ
        obtain ⟨-, hφ₁⟩ := Finset.mem_filter.1 hφ'
        refine (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun k _ => ?_))
        rw [flipWeight, if_pos (hφ₂ k), mul_comm]
        refine congrArg (_ * dim ·) ?_
        refine ((L.system hf).centreLabels_eq
          (fun a b hab => Option.some.inj hab ▸ (hφ₁ a).symm) hφ₂ hgl k (hlt k) _
          (hdiag k)).trans ?_
        rcases le_total (L.order k 0) (L.order k 2) with h | h
        · rw [min_eq_left h, max_eq_right h]
          rfl
        · rw [min_eq_right h, max_eq_left h,
            pairLabel_comm _ ((L.order k).injective.ne (by decide))]
          rfl
    · by_contra hk
      exact hne (Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk))
  · exact congrArg (faceColours _ st) ((L.sideCentre_atFace hf (Nat.le_of_lt_succ k.isLt) ha).symm.trans
      (L.sideCentre_atFace hf (L.stageOf_le a) (L.atFace_stageOf a)))

end Layering

namespace Presentation

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t₀ : Fin n → G}
  {d₀ : ReshetikhinTuraev.Component w → G} {o : Manifold.Orientation J M} {g : C(M, X)}
  (P : Presentation φ w t₀ d₀ o g) [T2Space M] {C : Fin (bookLayering w).flips → Set (page n)}
  {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) C h) {B : Set M} (hB : B = ∅)
  (ρ : PathDegree M G) {K : Type*} [Field K] {I I₀ : Type*} (gp gn : TetWeights K I I₀)
  (col : G → Finset I) (st : I → I → I → Finset I₀) (dim : I → K) (c : K)

/-- The colours of the triangles of the stages of a presentation, for labels on the binding. -/
def stageColours (β : Fin 6 ⊕ (ReshetikhinTuraev.Component w × Bool) → I)
    (k : ℕ) (i : Fin ((bookLayering w).withHeights hh).size) : Finset ((Fin 3 → I) × I₀) :=
  ((bookLayering w).withHeights hh).stageColours P.isBookMap_bookMap ρ col st
    (P.bindingCentre ∘ classEdge w) β k i

open scoped Classical in
/-- **The state sum of a presentation is a sum of traces**: over the labels on the six sides of
the rim and the two halves of slits of every component, of the closed products of the steps of
the flips of its book, with one factor `c⁻¹` for each of the `6 + 2 m` vertices. -/
theorem systemSum_system [Nonempty I] [Nonempty I₀] :
    systemSum ρ (P.system hh hB) gp gn col st dim c =
      c⁻¹ ^ (6 + 2 * Fintype.card (ReshetikhinTuraev.Component w)) *
        ∑ β ∈ Fintype.piFinset
            (fun z => col (P.bindingDegree ρ (classEdge w z))⁻¹),
          (∏ z, dim (β z)) *
            ∑ S ∈ (Fintype.piFinset fun k : Fin (((bookLayering w).withHeights hh).flips + 1) =>
                  Fintype.piFinset fun i => P.stageColours hh ρ col st β k i).filter
                (fun S => ∀ i, S (Fin.last _) i =
                  S 0 (((bookLayering w).withHeights hh).closing i)),
              ∏ k, ((bookLayering w).withHeights hh).transfer
                (((bookLayering w).withHeights hh).flipWeight gp gn dim) k
                (S k.castSucc) (S k.succ) := by
  set L := (bookLayering w).withHeights hh
  have hgl := P.isGlued_system hh hB
  have hgl' : (L.system P.isBookMap_bookMap).IsGlued := fun y y' e => hgl y y' e
  have hinj : Injective (P.bindingCentre ∘ classEdge w) := fun z z' e => by
    rw [← boundClass_classEdge w z, ← boundClass_classEdge w z']
    exact (P.bindingCentre_eq_iff _ _).1 e
  have hE : ∀ p, (∃ z, (P.bindingCentre ∘ classEdge w) z = p) ↔
      p ∈ (L.system P.isBookMap_bookMap).edgeCentres ∧
        p ∈ P.bookMap '' ((innerPage n)ᶜ ×ˢ univ) := by
    intro p
    constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨s, a, b, hab, e, -⟩ := P.exists_system_edge hh hB ρ (classEdge w z)
      exact ⟨(L.system P.isBookMap_bookMap).mem_edgeCentres.2 ⟨s, a, b, hab, e⟩,
        (boundMiddle w (classEdge w z), 0), ⟨boundMiddle_notMem w _, mem_univ _⟩,
        P.bookMap_zero _⟩
    · rintro ⟨hp, hm⟩
      obtain ⟨s, a, b, hab, rfl⟩ := (L.system P.isBookMap_bookMap).mem_edgeCentres.1 hp
      obtain ⟨y, hy⟩ := P.exists_bindingCentre_eq hh hB hab hm
      exact ⟨boundClass w y, ((P.bindingCentre_eq_iff _ _).2 (boundClass_classEdge w _)).trans hy⟩
  have hdeg : ∀ z, colourDeg ρ (L.system P.isBookMap_bookMap)
      ((P.bindingCentre ∘ classEdge w) z) = (P.bindingDegree ρ (classEdge w z))⁻¹ := fun z => by
    obtain ⟨s, a, b, hab, e, hd⟩ := P.exists_system_edge hh hB ρ (classEdge w z)
    rw [comp_apply, ← e, ← hd]
    exact congrArg (·⁻¹) (ρ.centreValue_eq id hgl hab)
  refine Eq.trans (L.systemSum_system P.isBookMap_bookMap ρ gp gn col st dim c hgl' hinj hE) ?_
  rw [← P.card_vertexPoints_system hh hB]
  simp only [hdeg]
  refine congrArg₂ (· * ·) rfl ?_
  congr!

end Presentation

end DefectTQFT.SurgeryHQFT.OpenBook

end
