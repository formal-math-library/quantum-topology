/-
Extension of diagrams from horns.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.LowSimplices
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.Pentagon
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Horns in the Duskin nerve

A horn of dimension at least three in the Duskin nerve contains all 1-cells.  In dimension three one
2-cell is missing, in dimension four one equation, and above nothing.

* `ComparisonTheorems.TCPresentation.exists_extension_horn_of_five_le`: dimension at least five.
* `ComparisonTheorems.TCPresentation.exists_extension_innerHorn_four`: inner horns of dimension four.
* `ComparisonTheorems.TCPresentation.exists_extension_horn_three`: dimension three, given the 2-cell.
-/

open CategoryTheory Simplicial SSet Bicategory Opposite Published2.DuskinNerve stdSimplex

universe u v w w'

namespace ComparisonTheorems.TCPresentation

variable {B : Type v} [Bicategory.{w, w'} B] {n : ℕ}

/-- A triangle lies in a horn if it misses a vertex other than that of the horn. -/
theorem stdTriangle_mem_horn_iff {q i j l : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ l) :
    (stdTriangle.{u} h h').simplex ∈ (Λ[n, q] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋2⦌) ↔
      ∃ a, a ≠ q ∧ a ≠ i ∧ a ≠ j ∧ a ≠ l := by
  rw [mem_horn_iff_notMem_range]
  refine exists_congr fun a => ?_
  have : a ∉ Set.range (stdTriangle.{u} h h').simplex ↔ a ≠ i ∧ a ≠ j ∧ a ≠ l := by
    rw [Set.mem_range, not_exists]
    refine ⟨fun ha => ⟨fun e => ha 0 e.symm, fun e => ha 1 e.symm, fun e => ha 2 e.symm⟩, ?_⟩
    rintro ⟨h₀, h₁, h₂⟩ b
    fin_cases b
    · exact h₀.symm
    · exact h₁.symm
    · exact h₂.symm
  rw [exists_prop, this]

/-- A tetrahedron lies in a horn if it misses a vertex other than that of the horn. -/
theorem stdTetrahedron_mem_horn_iff {q i j l m : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l)
    (h₃ : l ≤ m) :
    stdTetrahedron.{u} h₁ h₂ h₃ ∈ (Λ[n, q] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋3⦌) ↔
      ∃ a, a ≠ q ∧ a ≠ i ∧ a ≠ j ∧ a ≠ l ∧ a ≠ m := by
  rw [mem_horn_iff_notMem_range]
  refine exists_congr fun a => ?_
  have : a ∉ Set.range (stdTetrahedron.{u} h₁ h₂ h₃) ↔ a ≠ i ∧ a ≠ j ∧ a ≠ l ∧ a ≠ m := by
    rw [Set.mem_range, not_exists]
    refine ⟨fun ha => ⟨fun e => ha 0 e.symm, fun e => ha 1 e.symm, fun e => ha 2 e.symm,
      fun e => ha 3 e.symm⟩, ?_⟩
    rintro ⟨h₀, h₁, h₂, h₃⟩ b
    fin_cases b
    · exact h₀.symm
    · exact h₁.symm
    · exact h₂.symm
    · exact h₃.symm
  rw [exists_prop, this]

/-- A horn of dimension at least three contains all edges. -/
theorem containsEdges_horn (hn : 3 ≤ n) (q : Fin (n + 1)) :
    ContainsEdges (Λ[n, q] : (Δ[n] : SSet.{u}).Subcomplex) := fun s => by
  rw [horn_obj_eq_univ q 1 (by omega)]
  trivial

/-- A diagram on a horn of dimension at least four extends if its 2-cells satisfy the equations of
the tetrahedra outside the horn. -/
theorem exists_extension_horn (hn : 4 ≤ n) (q : Fin (n + 1))
    (V : Diagram ((Λ[n, q] : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}) B)
    (h : ∀ {i j l m : Fin (n + 1)} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m), i < j → j < l → l < m →
      (∀ a, a = q ∨ a = i ∨ a = j ∨ a = l ∨ a = m) → ∀ t₃ t₁ t₀ t₂,
      IsTetrahedron (V.comp (subTriangle (containsEdges_horn (by omega) q) h₁ h₂ t₃))
        (V.comp (subTriangle (containsEdges_horn (by omega) q) (h₁.trans h₂) h₃ t₁))
        (V.comp (subTriangle (containsEdges_horn (by omega) q) h₂ h₃ t₀))
        (V.comp (subTriangle (containsEdges_horn (by omega) q) h₁ (h₂.trans h₃) t₂))) :
    ∃ D : Diagram (Δ[n] : SSet.{u}) B, D.comap (Λ[n, q]).ι = V := by
  have hA := containsEdges_horn.{u} (n := n) (by omega) q
  have hA₂ : ∀ s : (Δ[n] : SSet.{u}) _⦋2⦌,
      s ∈ (Λ[n, q] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋2⦌) := fun s => by
    rw [horn_obj_eq_univ q 2 (by omega)]
    trivial
  refine ⟨_, comap_extensionData hA V (fun h h' => V.comp (subTriangle hA h h' (hA₂ _)))
    (fun _ _ _ => rfl) fun h₁ h₂ h₃ h₁' h₂' h₃' hs => h h₁ h₂ h₃ h₁' h₂' h₃' (fun a => ?_) _ _ _ _⟩
  rw [stdTetrahedron_mem_horn_iff] at hs
  by_contra hne
  simp only [not_or] at hne
  exact hs ⟨a, hne⟩

/-- A diagram on a horn of dimension at least five extends. -/
theorem exists_extension_horn_of_five_le (hn : 5 ≤ n) (q : Fin (n + 1))
    (V : Diagram ((Λ[n, q] : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}) B) :
    ∃ D : Diagram (Δ[n] : SSet.{u}) B, D.comap (Λ[n, q]).ι = V := by
  refine exists_extension_horn (by omega) q V fun {i j l m} _ _ _ _ _ _ h => ?_
  exfalso
  have : (Finset.univ : Finset (Fin (n + 1))) ⊆ {q, i, j, l, m} := fun a _ => by
    simpa using h a
  have h₁ := Finset.card_le_card this
  have h₂ : ({q, i, j, l, m} : Finset (Fin (n + 1))).card ≤ 5 := Finset.card_le_five
  rw [Finset.card_univ, Fintype.card_fin] at h₁
  omega

section Three

/-- Four vertices of a tetrahedron in ascending order. -/
theorem eq_of_lt_of_lt_of_lt : ∀ {i j l m : Fin 4}, i < j → j < l → l < m →
    i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 3 := by
  intro i j l m h₁ h₂ h₃
  simp only [Fin.ext_iff, Fin.lt_def] at *
  omega

variable {q : Fin 4} (V : Diagram ((Λ[3, q] : (Δ[3] : SSet.{u}).Subcomplex) : SSet.{u}) B)

/-- The 1-cell of a diagram on a three-dimensional horn between two vertices. -/
abbrev hornMap {i j : Fin 4} (h : i ≤ j) :
    V.obj (subPt (containsEdges_horn le_rfl q) i) ⟶ V.obj (subPt (containsEdges_horn le_rfl q) j) :=
  V.map (subEdge (containsEdges_horn le_rfl q) h)

/-- A diagram on a horn of dimension three extends along a 2-cell on the missing triangle that
satisfies the equation of the tetrahedron. -/
theorem exists_extension_horn_three {a b c : Fin 4} (hab : a ≤ b) (hbc : b ≤ c)
    (hm : ∀ {i j l : Fin 4}, i ≤ j → j ≤ l → (∀ a, a = q ∨ a = i ∨ a = j ∨ a = l) →
      i = a ∧ j = b ∧ l = c) (hn : ∀ d, d = q ∨ d = a ∨ d = b ∨ d = c)
    (τ : hornMap V hab ≫ hornMap V hbc ≅ hornMap V (hab.trans hbc))
    (h : ∀ θ : ∀ {i j l : Fin 4} (h : i ≤ j) (h' : j ≤ l),
        hornMap V h ≫ hornMap V h' ≅ hornMap V (h.trans h'),
      (∀ {i j l : Fin 4} (h : i ≤ j) (h' : j ≤ l) ht,
        θ h h' = V.comp (subTriangle (containsEdges_horn le_rfl q) h h' ht)) → θ hab hbc = τ →
      IsTetrahedron (θ (show (0 : Fin 4) ≤ 1 by decide) (show (1 : Fin 4) ≤ 2 by decide))
        (θ (show (0 : Fin 4) ≤ 2 by decide) (show (2 : Fin 4) ≤ 3 by decide))
        (θ (show (1 : Fin 4) ≤ 2 by decide) (show (2 : Fin 4) ≤ 3 by decide))
        (θ (show (0 : Fin 4) ≤ 1 by decide) (show (1 : Fin 4) ≤ 3 by decide))) :
    ∃ D : Diagram (Δ[3] : SSet.{u}) B, D.comap (Λ[3, q]).ι = V := by
  have hA := containsEdges_horn.{u} (n := 3) le_rfl q
  have hm' : ∀ {i j l : Fin 4} (h : i ≤ j) (h' : j ≤ l), (stdTriangle.{u} h h').simplex ∉
      (Λ[3, q] : (Δ[3] : SSet.{u}).Subcomplex).obj (op ⦋2⦌) → i = a ∧ j = b ∧ l = c :=
    fun {i j l} h h' ht => hm h h' fun a => by
      rw [stdTriangle_mem_horn_iff] at ht
      by_contra hne
      simp only [not_or] at hne
      exact ht ⟨a, hne⟩
  have hn' : (stdTriangle.{u} hab hbc).simplex ∉
      (Λ[3, q] : (Δ[3] : SSet.{u}).Subcomplex).obj (op ⦋2⦌) := by
    rw [stdTriangle_mem_horn_iff]
    rintro ⟨d, hd⟩
    rcases hn d with h | h | h | h
    exacts [hd.1 h, hd.2.1 h, hd.2.2.1 h, hd.2.2.2 h]
  refine ⟨_, comap_extensionData hA V (fillComp hA V τ hm') (fillComp_of_mem hA V τ hm')
    fun {i j l m} h₁ h₂ h₃ h₁' h₂' h₃' _ => ?_⟩
  obtain ⟨rfl, rfl, rfl, rfl⟩ := eq_of_lt_of_lt_of_lt h₁' h₂' h₃'
  exact h (fillComp hA V τ hm') (fillComp_of_mem hA V τ hm') (fillComp_of_not_mem hA V τ hm' hn')

/-- The 2-cells of a diagram on a horn of dimension three. -/
abbrev hornComp₃ {i j l : Fin 4} (h : i ≤ j) (h' : j ≤ l)
    (ht : ∃ a, a ≠ q ∧ a ≠ i ∧ a ≠ j ∧ a ≠ l) :
    hornMap V h ≫ hornMap V h' ≅ hornMap V (h.trans h') :=
  V.comp (subTriangle (containsEdges_horn le_rfl q) h h' ((stdTriangle_mem_horn_iff h h').2 ht))

/-- A diagram on an inner horn of dimension three extends. -/
theorem exists_extension_innerHorn_three (h₀ : 0 < q) (h₃ : q < 3) :
    ∃ D : Diagram (Δ[3] : SSet.{u}) B, D.comap (Λ[3, q]).ι = V := by
  have h01 : (0 : Fin 4) ≤ 1 := by decide
  have h12 : (1 : Fin 4) ≤ 2 := by decide
  have h23 : (2 : Fin 4) ≤ 3 := by decide
  obtain rfl | rfl : q = 1 ∨ q = 2 := by
    simp only [Fin.ext_iff, Fin.lt_def] at *
    omega
  · refine exists_extension_horn_three V (h01.trans h12) h23 (by decide) (by decide)
      ((whiskerRightIso (hornComp₃ V h01 h12 (by decide)) (hornMap V h23)).symm ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso (hornMap V h01) (hornComp₃ V h12 h23 (by decide)) ≪≫
          hornComp₃ V h01 (h12.trans h23) (by decide)) fun θ hθ hτ => ?_
    rw [hτ, hθ h01 h12 ((stdTriangle_mem_horn_iff _ _).2 (by decide)),
      hθ h12 h23 ((stdTriangle_mem_horn_iff _ _).2 (by decide)),
      hθ h01 (h12.trans h23) ((stdTriangle_mem_horn_iff _ _).2 (by decide))]
    simp [IsTetrahedron]
  · refine exists_extension_horn_three V h01 (h12.trans h23) (by decide) (by decide)
      ((whiskerLeftIso (hornMap V h01) (hornComp₃ V h12 h23 (by decide))).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (hornComp₃ V h01 h12 (by decide)) (hornMap V h23) ≪≫
          hornComp₃ V (h01.trans h12) h23 (by decide)) fun θ hθ hτ => ?_
    rw [hτ, hθ h01 h12 ((stdTriangle_mem_horn_iff _ _).2 (by decide)),
      hθ h12 h23 ((stdTriangle_mem_horn_iff _ _).2 (by decide)),
      hθ (h01.trans h12) h23 ((stdTriangle_mem_horn_iff _ _).2 (by decide))]
    simp [IsTetrahedron]

end Three

section Four

variable {q : Fin 5} (V : Diagram ((Λ[4, q] : (Δ[4] : SSet.{u}).Subcomplex) : SSet.{u}) B)

/-- The 2-cell of a diagram on a four-dimensional horn at three vertices. -/
def hornComp {i j l : Fin 5} (h : i ≤ j) (h' : j ≤ l) :
    V.map (subEdge (containsEdges_horn (by omega) q) h) ≫
        V.map (subEdge (containsEdges_horn (by omega) q) h') ≅
      V.map (subEdge (containsEdges_horn (by omega) q) (h.trans h')) :=
  V.comp (subTriangle (containsEdges_horn (by omega) q) h h' (by
    rw [horn_obj_eq_univ q 2 (by omega)]
    trivial))

/-- The equation of the tetrahedra of a four-dimensional horn. -/
theorem isTetrahedron_hornComp {i j l m : Fin 5} (h₁ : i ≤ j) (h₂ : j ≤ l) (h₃ : l ≤ m)
    (h : ∃ a, a ≠ q ∧ a ≠ i ∧ a ≠ j ∧ a ≠ l ∧ a ≠ m) :
    IsTetrahedron (hornComp V h₁ h₂) (hornComp V (h₁.trans h₂) h₃) (hornComp V h₂ h₃)
      (hornComp V h₁ (h₂.trans h₃)) :=
  isTetrahedron_comp _ V h₁ h₂ h₃ ((stdTetrahedron_mem_horn_iff h₁ h₂ h₃).2 h) _ _ _ _

end Four

/-- The vertices of a tetrahedron opposite to an inner vertex. -/
theorem eq_of_opposite_inner : ∀ {q i j l m : Fin 5}, 0 < q → q < 4 → i < j → j < l → l < m →
    (∀ a, a = q ∨ a = i ∨ a = j ∨ a = l ∨ a = m) →
      (q = 1 ∧ i = 0 ∧ j = 2 ∧ l = 3 ∧ m = 4) ∨ (q = 2 ∧ i = 0 ∧ j = 1 ∧ l = 3 ∧ m = 4) ∨
        (q = 3 ∧ i = 0 ∧ j = 1 ∧ l = 2 ∧ m = 4) := by
  intro q i j l m h₀ h₄ h₁ h₂ h₃ h
  have e₀ := h 0
  have e₁ := h 1
  have e₂ := h 2
  have e₃ := h 3
  have e₄ := h 4
  simp only [Fin.ext_iff, Fin.lt_def] at *
  omega

/-- A diagram on an inner horn of dimension four extends. -/
theorem exists_extension_innerHorn_four {q : Fin 5} (h₀ : 0 < q) (h₄ : q < 4)
    (V : Diagram ((Λ[4, q] : (Δ[4] : SSet.{u}).Subcomplex) : SSet.{u}) B) :
    ∃ D : Diagram (Δ[4] : SSet.{u}) B, D.comap (Λ[4, q]).ι = V := by
  have h01 : (0 : Fin 5) ≤ 1 := by decide
  have h12 : (1 : Fin 5) ≤ 2 := by decide
  have h23 : (2 : Fin 5) ≤ 3 := by decide
  have h34 : (3 : Fin 5) ≤ 4 := by decide
  refine exists_extension_horn le_rfl q V fun {i j l m} h₁ h₂ h₃ h₁' h₂' h₃' h t₃ t₁ t₀ t₂ => ?_
  change IsTetrahedron (hornComp V h₁ h₂) (hornComp V (h₁.trans h₂) h₃) (hornComp V h₂ h₃)
    (hornComp V h₁ (h₂.trans h₃))
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ :=
    eq_of_opposite_inner h₀ h₄ h₁' h₂' h₃' h
  · exact IsTetrahedron.acde (isTetrahedron_hornComp V h01 h12 h23 (by decide))
      (isTetrahedron_hornComp V h01 h12 (h23.trans h34) (by decide))
      (isTetrahedron_hornComp V h01 (h12.trans h23) h34 (by decide))
      (isTetrahedron_hornComp V h12 h23 h34 (by decide))
  · exact IsTetrahedron.abde (isTetrahedron_hornComp V h01 h12 h23 (by decide))
      (isTetrahedron_hornComp V h01 h12 (h23.trans h34) (by decide))
      (isTetrahedron_hornComp V (h01.trans h12) h23 h34 (by decide))
      (isTetrahedron_hornComp V h12 h23 h34 (by decide))
  · exact IsTetrahedron.abce (isTetrahedron_hornComp V h01 h12 h23 (by decide))
      (isTetrahedron_hornComp V h01 (h12.trans h23) h34 (by decide))
      (isTetrahedron_hornComp V (h01.trans h12) h23 h34 (by decide))
      (isTetrahedron_hornComp V h12 h23 h34 (by decide))

end ComparisonTheorems.TCPresentation
