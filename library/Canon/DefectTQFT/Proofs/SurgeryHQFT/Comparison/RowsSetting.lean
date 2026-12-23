/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookRowKernels
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Comparison.BookRowLabels
import Canon.Lemmas.HQFT.StateSum.StateBases
import Canon.Lemmas.StateSum.Graded.Moves
import Canon.Lemmas.StateSum.RowFrame

/-!
# The labels of the rows of a presentation

The rows of slits need labels of finitely many degrees only: of the degrees of the sides of the
stages and of the rim, their inverses, their products in pairs and the degrees of the inner sides
that the rim and the slits determine.  Over such a finite set of degrees the representatives of a
graded category are a label family with duals, separating trace and complete triangles in every
order of the corners.

## Main results

* `StateSum.exists_degrees_isRowCovered`: finitely many degrees cover the inner sides of a row.
* `StateSum.Graded.IsLabelFamily.sum_covec102_comp_vec102`, …: completeness in five orders.
* `HQFT.StateSum.Reps.covers_inv`, `finLabel_separates`, `finTraceDual`: the label family of a
  finite set of degrees.
* `DefectTQFT.SurgeryHQFT.OpenBook.Presentation.exists_rowDegrees`: the degrees of a
  presentation.
-/

open CategoryTheory MonoidalCategory TensorCat TensorNetwork Set Function
open scoped Manifold ContDiff

universe u u₁ v₁ w w' v' z

noncomputable section

namespace StateSum

section Covered

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {G : Type w} [Group G] {γ : Grading G C}

/-- The degrees of the inner sides of a part of a row are given by those of the labels. -/
theorem slotsDegrees_eq_of_deg {J : Type*} (deg : J → G) {r : RimLabels J} {r' : RimLabels G}
    (h₅ : deg r.topRight = r'.topRight) (h₄ : deg r.rightSide = r'.rightSide)
    (h₃ : deg r.bottomRight = r'.bottomRight) : ∀ ts : List (G × J × J),
    slotsDegrees deg r ts =
      slotsDegrees id r' (ts.map fun t => (t.1, deg t.2.1, deg t.2.2))
  | [] => by simp [slotsDegrees, h₅, h₄, h₃]
  | t :: ts => by simp [slotsDegrees, slotsDegrees_eq_of_deg deg h₅ h₄ h₃ ts]

/-- **Finitely many degrees cover the inner sides of a row**: they depend on the degrees at the
rim and at the slits only. -/
theorem exists_degrees_isRowCovered (r' : RimLabels G) : ∀ td : List (G × G × G),
    ∃ F : Set G, F.Finite ∧ ∀ {J : Type z} (deg : J → G) (S : J → C) (r : RimLabels J)
      (ts : List (G × J × J)), deg r.leftSide = r'.leftSide → deg r.bottomLeft = r'.bottomLeft →
      deg r.bottomRight = r'.bottomRight → deg r.rightSide = r'.rightSide →
      deg r.topRight = r'.topRight → ts.map (fun t => (t.1, deg t.2.1, deg t.2.2)) = td →
      (∀ g ∈ F, Graded.Covers γ deg S g) → IsRowCovered deg r γ S ts := by
  have slots : ∀ td : List (G × G × G), ∃ F : Set G, F.Finite ∧
      ∀ {J : Type z} (deg : J → G) (S : J → C) (r : RimLabels J) (ts : List (G × J × J)),
        deg r.bottomRight = r'.bottomRight → deg r.rightSide = r'.rightSide →
        deg r.topRight = r'.topRight → ts.map (fun t => (t.1, deg t.2.1, deg t.2.2)) = td →
        (∀ g ∈ F, Graded.Covers γ deg S g) → IsSlotsCovered deg r γ S ts := by
    intro td
    induction td with
    | nil =>
      refine ⟨{r'.topRight * r'.rightSide}, Set.finite_singleton _,
        fun deg S r ts h₃ h₄ h₅ hts hF => ?_⟩
      obtain rfl := List.map_eq_nil_iff.1 hts
      show Graded.Covers γ deg S _
      rw [h₅, h₄]
      exact hF _ rfl
    | cons a td ih =>
      obtain ⟨F, hfin, h⟩ := ih
      let p := slotsDegrees id r' td
      let q := slotsDegrees id r' (a :: td)
      refine ⟨{a.1, p.2 * a.1⁻¹, p.1 * (p.2 * a.1⁻¹), q.1, q.2} ∪ F,
        (Set.toFinite _).union hfin, fun deg S r ts h₃ h₄ h₅ hts hF => ?_⟩
      obtain ⟨t, ts, rfl, rfl, hts'⟩ := List.map_eq_cons_iff.1 hts
      have e := slotsDegrees_eq_of_deg deg h₅ h₄ h₃ ts
      have e' := slotsDegrees_eq_of_deg deg h₅ h₄ h₃ (t :: ts)
      rw [hts'] at e
      rw [List.map_cons, hts'] at e'
      refine ⟨?_, h deg S r ts h₃ h₄ h₅ hts' fun g hg => hF g (Or.inr hg)⟩
      rw [e, e']
      exact ⟨hF _ (by simp), hF _ (by simp [p]), hF _ (by simp [p]), hF _ (by simp [q]),
        hF _ (by simp [q])⟩
  intro td
  obtain ⟨F, hfin, h⟩ := slots td
  let p := slotsDegrees id r' td
  let e := r'.bottomLeft⁻¹ * r'.leftSide⁻¹
  refine ⟨{e, p.2 * e, p.1 * (p.2 * e)} ∪ F, (Set.toFinite _).union hfin,
    fun deg S r ts h₁ h₂ h₃ h₄ h₅ hts hF => ?_⟩
  have hd := slotsDegrees_eq_of_deg deg h₅ h₄ h₃ ts
  rw [hts] at hd
  rw [IsRowCovered, hd, h₁, h₂]
  exact ⟨hF _ (by simp [e]), hF _ (by simp [p, e]), hF _ (by simp [p, e]),
    h deg S r ts h₃ h₄ h₅ hts fun g hg => hF g (Or.inr hg)⟩

end Covered

namespace Graded.IsLabelFamily

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k} {G : Type w} [Group G] [DecidableEq G]
  {γ : Grading G C} {J : Type*} [Fintype J] {S S' : J → C} {deg : J → G}
  (hS : Graded.IsLabelFamily k γ deg S) (D : ∀ j, TraceDual tr (S j) (S' j))
  {I₀ : Type*} [Fintype I₀]
  {B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)} {B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b)}
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))
  (hB : ∀ a b c : J, IsDualPair (tracePairing tr (S b) (S a ⊗ S c)) (B a b c) (B' a b c))

include hS hcyc hB

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- Completeness of the triangles in the order `012`. -/
theorem sum_covec012_comp_vec012 (a c : J) (hg : Covers γ deg S (deg a * deg c)) :
    ∑ j ∈ Finset.univ.filter (fun j => deg j = deg a * deg c), tr (S j) (𝟙 (S j)) • ∑ i,
        covec012 S S' D B B' a j c i ≫ vec012 S S' D B B' a j c i =
      𝟙 (S a ⊗ S c) :=
  sum_fibre_smul_sum_comp hS tr hg (γ.tensor_mem (hS.mem a) (hS.mem c))
    (fun j i => vec012 S S' D B B' a j c i) (fun j i => covec012 S S' D B B' a j c i)
    fun j _ => isDualPair_cornerState S S' D B B' hcyc hB a j c 0 1 2
      (by decide) (by decide) (by decide)

variable (hinv : ∀ j, Covers γ deg S (deg j)⁻¹)

include hinv

/-- Completeness of the triangles in the order `021`. -/
theorem sum_covec021_comp_vec021 (a b : J) (hg : Covers γ deg S ((deg a)⁻¹ * deg b)) :
    ∑ j ∈ Finset.univ.filter (fun j => deg j = (deg a)⁻¹ * deg b), tr (S j) (𝟙 (S j)) • ∑ i,
        covec021 S S' D B B' a b j i ≫ vec021 S S' D B B' a b j i =
      𝟙 (S' a ⊗ S b) :=
  sum_fibre_smul_sum_comp hS tr hg (γ.tensor_mem ((hS.dual S' D hinv).mem a) (hS.mem b))
    (fun j i => vec021 S S' D B B' a b j i) (fun j i => covec021 S S' D B B' a b j i)
    fun j _ => isDualPair_cornerState S S' D B B' hcyc hB a b j 0 2 1
      (by decide) (by decide) (by decide)

/-- Completeness of the triangles in the order `102`. -/
theorem sum_covec102_comp_vec102 (b c : J) (hg : Covers γ deg S (deg b * (deg c)⁻¹)) :
    ∑ j ∈ Finset.univ.filter (fun j => deg j = deg b * (deg c)⁻¹), tr (S j) (𝟙 (S j)) • ∑ i,
        covec102 S S' D B B' j b c i ≫ vec102 S S' D B B' j b c i =
      𝟙 (S b ⊗ S' c) :=
  sum_fibre_smul_sum_comp hS tr hg (γ.tensor_mem (hS.mem b) ((hS.dual S' D hinv).mem c))
    (fun j i => vec102 S S' D B B' j b c i) (fun j i => covec102 S S' D B B' j b c i)
    fun j _ => isDualPair_cornerState S S' D B B' hcyc hB j b c 1 0 2
      (by decide) (by decide) (by decide)

/-- Completeness of the triangles in the order `120`. -/
theorem sum_covec120_comp_vec120 (a b : J) (hg : Covers γ deg S ((deg b)⁻¹ * deg a)) :
    ∑ j ∈ Finset.univ.filter (fun j => deg j = (deg a)⁻¹ * deg b), tr (S j) (𝟙 (S j)) • ∑ i,
        covec120 S S' D B B' a b j i ≫ vec120 S S' D B B' a b j i =
      𝟙 (S' b ⊗ S a) := by
  simp only [← (D _).tr_id_eq hcyc]
  rw [Finset.filter_congr fun j _ => show deg j = (deg a)⁻¹ * deg b ↔
    (deg j)⁻¹ = (deg b)⁻¹ * deg a by rw [inv_eq_iff_eq_inv, mul_inv_rev, inv_inv]]
  exact sum_fibre_smul_sum_comp (hS.dual S' D hinv) tr (hS.covers_dual S' D hinv hg)
    (γ.tensor_mem ((hS.dual S' D hinv).mem b) (hS.mem a))
    (fun j i => vec120 S S' D B B' a b j i) (fun j i => covec120 S S' D B B' a b j i)
    fun j _ => isDualPair_cornerState S S' D B B' hcyc hB a b j 1 2 0
      (by decide) (by decide) (by decide)

/-- Completeness of the triangles in the order `201`. -/
theorem sum_covec201_comp_vec201 (b c : J) (hg : Covers γ deg S (deg c * (deg b)⁻¹)) :
    ∑ j ∈ Finset.univ.filter (fun j => deg j = deg b * (deg c)⁻¹), tr (S j) (𝟙 (S j)) • ∑ i,
        covec201 S S' D B B' j b c i ≫ vec201 S S' D B B' j b c i =
      𝟙 (S c ⊗ S' b) := by
  simp only [← (D _).tr_id_eq hcyc]
  rw [Finset.filter_congr fun j _ => show deg j = deg b * (deg c)⁻¹ ↔
    (deg j)⁻¹ = deg c * (deg b)⁻¹ by rw [inv_eq_iff_eq_inv, mul_inv_rev, inv_inv]]
  exact sum_fibre_smul_sum_comp (hS.dual S' D hinv) tr (hS.covers_dual S' D hinv hg)
    (γ.tensor_mem (hS.mem c) ((hS.dual S' D hinv).mem b))
    (fun j i => vec201 S S' D B B' j b c i) (fun j i => covec201 S S' D B B' j b c i)
    fun j _ => isDualPair_cornerState S S' D B B' hcyc hB j b c 2 0 1
      (by decide) (by decide) (by decide)

end Graded.IsLabelFamily

end StateSum

namespace HQFT.StateSum.Reps

open _root_.StateSum

variable {k : Type u} [Field k] {G : Type w} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {F : Finset G}

/-- The inverse of the degree of a label is covered in a set closed under inverses. -/
theorem covers_inv (hF : ∀ g ∈ F, g⁻¹ ∈ F) (j : R.FinLabel F) :
    Graded.Covers γ (Graded.labelDeg F) (Graded.label R.S F) (Graded.labelDeg F j)⁻¹ :=
  Graded.covers_label R.isRepresentative F (hF _ j.1.2)

/-- The duality of the labels of a finite set of degrees with their right duals. -/
def finTraceDual (j : R.FinLabel F) :
    TraceDual (scalarTraceForm k) (Graded.label R.S F j) ((Graded.label R.S F j)ᘁ : C) :=
  traceDualOfIso k (Iso.refl _)

/-- The trace form separates morphisms. -/
theorem finLabel_separates (hγ : γ.IsGFusion k) {X Y : C} (y y' : Y ⟶ X)
    (h : ∀ g : X ⟶ Y, scalarTraceForm k X (g ≫ y) = scalarTraceForm k X (g ≫ y')) : y = y' :=
  sub_eq_zero.1 <| eq_zero_of_scalarTraceForm_comp_eq_zero k hγ.unit_end hγ.isNonDegenerate _
    fun g => by
      rw [scalarTraceForm_comp_comm, Preadditive.comp_sub, map_sub, sub_eq_zero]
      exact h g

end HQFT.StateSum.Reps

namespace DefectTQFT.SurgeryHQFT.OpenBook.Presentation

open Stages StateSum
open ReshetikhinTuraev (Component)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {Jm : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold Jm ∞ M]
  {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t₀ : Fin n → G} {d₀ : Component w → G}
  {o : Manifold.Orientation Jm M} {g : C(M, X)} (P : Presentation φ w t₀ d₀ o g) [T2Space M]
  {Cs : Fin (bookLayering w).flips → Set (page n)} {h : ℕ → page n → ℝ}
  (hh : IsHeights (fun k => (bookLayering w).quad k '' innerSquare) Cs h) (ρ : PathDegree M G)

/-- The labels of a row before a letter from those of the rim and of the halves of slits. -/
abbrev bookSlots {J : Type*} (σ : Component w × Bool → J) (j : ℕ) : List (G × J × J) :=
  rowSlots (P.stageEdge hh ρ j) (slitPair (stageLab w j) σ)

omit [T2Space M] in
/-- **The degrees of the rows of a presentation**: some finite set of degrees, as large as wanted,
contains one and its inverses, the degrees of the sides of the stages and of the binding and the
products of two of them, and its representatives cover the inner sides of every row. -/
theorem exists_rowDegrees {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
    (R : HQFT.StateSum.Reps k γ) (F₀ : Finset G) :
    ∃ F : Finset G, F₀ ⊆ F ∧ 1 ∈ F ∧ (∀ g ∈ F, g⁻¹ ∈ F) ∧
      (∀ l ≤ (bookFlips w).length, ∀ i a b, P.bookDegree hh ρ l i a b ∈ F) ∧
      (∀ z, P.bindingDegree ρ (classEdge w z) ∈ F) ∧
      (∀ g₁ g₂ : G, (∃ l ≤ (bookFlips w).length, ∃ i a b, P.bookDegree hh ρ l i a b = g₁) →
        (∃ l ≤ (bookFlips w).length, ∃ i a b, P.bookDegree hh ρ l i a b = g₂) → g₁ * g₂ ∈ F) ∧
      ∀ (r : Fin 6 → R.FinLabel F) (σ : Component w × Bool → R.FinLabel F),
        (∀ p, Graded.labelDeg F (r p) = (P.bindingDegree ρ (classEdge w (.inl p)))⁻¹) →
        (∀ z, Graded.labelDeg F (σ z) = (P.bindingDegree ρ (classEdge w (.inr z)))⁻¹) →
        ∀ j ≤ (bookWord w).length, IsRowCovered (Graded.labelDeg F) (rowRim r) γ
          (Graded.label R.S F) (P.bookSlots hh ρ σ j) := by
  classical
  set ε : Fin 6 → G := fun p => (P.bindingDegree ρ (classEdge w (.inl p)))⁻¹ with hε
  set e : Component w × Bool → G := fun z => (P.bindingDegree ρ (classEdge w (.inr z)))⁻¹ with he
  choose Fc hfin hcov using fun j : Fin ((bookWord w).length + 1) =>
    exists_degrees_isRowCovered.{u₁, v₁, w', w'} (γ := γ) (rowRim ε) (P.bookSlots hh ρ e j)
  let D : Finset G := (Finset.univ : Finset (Fin ((bookFlips w).length + 1) ×
      Fin (4 * (n + 1)) × Fin 3 × Fin 3)).image fun q => P.bookDegree hh ρ q.1 q.2.1 q.2.2.1 q.2.2.2
  let F' : Finset G := F₀ ∪ D ∪ Finset.univ.image (fun z => P.bindingDegree ρ (classEdge w z)) ∪
    (D ×ˢ D).image (fun q => q.1 * q.2) ∪ Finset.univ.biUnion (fun j => (hfin j).toFinset) ∪ {1}
  have hD : ∀ l ≤ (bookFlips w).length, ∀ i a b, P.bookDegree hh ρ l i a b ∈ D :=
    fun l hl i a b => Finset.mem_image.2
      ⟨(⟨l, Nat.lt_succ_of_le hl⟩, i, a, b), Finset.mem_univ _, rfl⟩
  refine ⟨F' ∪ F'.image (·⁻¹), fun g hg => ?_, ?_, fun g hg => ?_, fun l hl i a b => ?_,
    fun z => ?_, fun g₁ g₂ h₁ h₂ => ?_, fun r σ hr hσ j hj => ?_⟩
  · exact Finset.mem_union_left _ (by simp [F', hg])
  · exact Finset.mem_union_left _ (by simp [F'])
  · rcases Finset.mem_union.1 hg with hg | hg
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
      exact Finset.mem_union_left _ (by rwa [inv_inv])
  · exact Finset.mem_union_left _ (by simp [F', hD l hl i a b])
  · refine Finset.mem_union_left _ ?_
    simp only [F', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact .inl (.inl (.inl (.inr ⟨z, rfl⟩)))
  · obtain ⟨l, hl, i, a, b, rfl⟩ := h₁
    obtain ⟨l', hl', i', a', b', rfl⟩ := h₂
    refine Finset.mem_union_left _ ?_
    simp only [F', Finset.mem_union, Finset.mem_image]
    exact .inl (.inl (.inr ⟨(_, _), Finset.mem_product.2 ⟨hD l hl i a b, hD l' hl' i' a' b'⟩,
      rfl⟩))
  · refine hcov ⟨j, Nat.lt_succ_of_le hj⟩ _ _ _ _ (hr 1) (hr 2) (hr 3) (hr 4) (hr 5) ?_
      fun g hg => Graded.covers_label R.isRepresentative _ (Finset.mem_union_left _ ?_)
    · rw [bookSlots, rowSlots, List.map_ofFn]
      exact congrArg List.ofFn (funext fun l => by simp [slitPair, hσ, he])
    · simp only [F', Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
      exact .inl (.inr ⟨_, (hfin _).mem_toFinset.2 hg⟩)

end DefectTQFT.SurgeryHQFT.OpenBook.Presentation

end
