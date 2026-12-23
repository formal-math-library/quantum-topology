/-
Tests of the compatible levels of a multi-diagram and of generic families over its triangles.
-/
import Canon.FloerAnalysis.HatComplex
import Canon.FloerAnalysis.TriangleLevels
import Canon.Lemmas.FloerAnalysis.Diagram.GridPairDiagram
import Canon.Lemmas.FloerAnalysis.Diagram.MultiDiagramData
import Canon.Lemmas.FloerAnalysis.Diagram.TorusData
import Canon.Lemmas.FloerAnalysis.Diagram.TorusTripleDiagram
import Canon.Lemmas.FloerAnalysis.Grid.TorusPeriodic
import Canon.Lemmas.FloerAnalysis.TRI.Levels

/-!
# Tests of levels on multi-diagrams

Shifts form a vector space of changes of levels, the levels for no point are the shifts, levels
for disjoint sets of points add, and for two families the levels of the pointed diagram are
compatible levels.  For three families a generic choice over the triangles is a generic family
over the one triangle.

On the three straight circles of the torus with the basepoint in the hexagon a triangle is free of
it: for one point in each of the two triangles compatible levels exist, differ by one along that
triangle and are no shift, and constants that do not add along the triple are no shift.  On the
two-by-two grid of the unknot the centres of the squares with an `X` have levels, and from the
first to the second end of a rectangle these drop by one.  For points off the circles two systems
of levels differ by a shift.  For the complex structure generic families exist, for zero paths
none, and none when only the path at the third vertex is zero.
-/

namespace FloerAnalysis.TriangleLevelsTests

noncomputable section

open HeegaardFloer
open scoped Manifold

variable {n : ℕ} (D : MultiDiagram n)

/-- The zero numbers are a shift. -/
theorem isLevelShift_zero : D.IsLevelShift fun _ _ _ => 0 :=
  ⟨fun _ _ _ _ _ _ _ => sub_self 0, fun _ _ _ _ _ _ _ _ _ _ => by simp⟩

/-- Shifts add. -/
theorem isLevelShift_add {c c' : ∀ i j, D.Generator i j → ℚ} (h : D.IsLevelShift c)
    (h' : D.IsLevelShift c') : D.IsLevelShift fun i j x => c i j x + c' i j x :=
  ⟨fun i j hij x y φ hφ => by linear_combination h.1 i j hij x y φ hφ + h'.1 i j hij x y φ hφ,
    fun i j l hij hjl x y v ψ hψ => by
      linear_combination h.2 i j l hij hjl x y v ψ hψ + h'.2 i j l hij hjl x y v ψ hψ⟩

/-- A rational multiple of a shift is a shift. -/
theorem isLevelShift_smul (r : ℚ) {c : ∀ i j, D.Generator i j → ℚ} (h : D.IsLevelShift c) :
    D.IsLevelShift fun i j x => r * c i j x :=
  ⟨fun i j hij x y φ hφ => by linear_combination r * h.1 i j hij x y φ hφ,
    fun i j l hij hjl x y v ψ hψ => by linear_combination r * h.2 i j l hij hjl x y v ψ hψ⟩

/-- Numbers that are constant on every pair and add along the triples are a shift, whatever the
discs and the triangles are. -/
theorem isLevelShift_of_constants (a : Fin n → Fin n → ℚ)
    (ha : ∀ i j l, i < j → j < l → a i j + a j l = a i l) :
    D.IsLevelShift fun i j _ => a i j :=
  ⟨fun _ _ _ _ _ _ _ => sub_self _, fun i j l hij hjl _ _ _ _ _ =>
    sub_eq_zero.2 (ha i j l hij hjl)⟩

/-- A shift changes compatible levels into compatible levels. -/
theorem isLevelSystem_add_shift {z : Finset D.Surface} {A c : ∀ i j, D.Generator i j → ℚ}
    (hA : D.IsLevelSystem z A) (hc : D.IsLevelShift c) :
    D.IsLevelSystem z fun i j x => A i j x + c i j x :=
  ⟨fun i j hij x y φ hφ m hm => by
      linear_combination hA.1 i j hij x y φ hφ m hm + hc.1 i j hij x y φ hφ,
    fun i j l hij hjl x y v ψ hψ m hm => by
      linear_combination hA.2 i j l hij hjl x y v ψ hψ m hm + hc.2 i j l hij hjl x y v ψ hψ⟩

/-- The levels for no point are the shifts. -/
theorem isLevelSystem_empty_iff (A : ∀ i j, D.Generator i j → ℚ) :
    D.IsLevelSystem ∅ A ↔ D.IsLevelShift A := by
  constructor
  · exact fun h => ⟨fun i j hij x y φ hφ => by
        simpa using h.1 i j hij x y φ hφ 0 (by simp),
      fun i j l hij hjl x y v ψ hψ => by
        simpa using h.2 i j l hij hjl x y v ψ hψ 0 (by simp)⟩
  · exact fun h => ⟨fun i j hij x y φ hφ m _ => by simpa using h.1 i j hij x y φ hφ,
      fun i j l hij hjl x y v ψ hψ m _ => by simpa using h.2 i j l hij hjl x y v ψ hψ⟩

/-- The levels for two disjoint sets of points add to levels for their union. -/
theorem isLevelSystem_union [DecidableEq D.Surface] {z z' : Finset D.Surface}
    (hd : Disjoint z z') {A A' : ∀ i j, D.Generator i j → ℚ} (h : D.IsLevelSystem z A)
    (h' : D.IsLevelSystem z' A') :
    D.IsLevelSystem (z ∪ z') fun i j x => A i j x + A' i j x :=
  ⟨fun i j hij x y φ hφ m hm => by
      rw [Finset.sum_union hd]
      linear_combination h.1 i j hij x y φ hφ m (fun p hp => hm p (Finset.mem_union_left _ hp)) +
        h'.1 i j hij x y φ hφ m (fun p hp => hm p (Finset.mem_union_right _ hp)),
    fun i j l hij hjl x y v ψ hψ m hm => by
      rw [Finset.sum_union hd]
      linear_combination
        h.2 i j l hij hjl x y v ψ hψ m (fun p hp => hm p (Finset.mem_union_left _ hp)) +
          h'.2 i j l hij hjl x y v ψ hψ m (fun p hp => hm p (Finset.mem_union_right _ hp))⟩

/-- For two families, levels of the pointed diagram for `z` are compatible levels. -/
theorem isLevelSystem_of_isLevel (E : MultiDiagram 2) {z : Finset E.Surface}
    {A : (E.pair 0 1 (by decide)).Generator → ℚ}
    (hA : (E.pair 0 1 (by decide)).IsLevel z A) (B : ∀ i j, E.Generator i j → ℚ)
    (hB : ∀ x, B 0 1 x = A x) : E.IsLevelSystem z B := by
  refine ⟨fun i j hij x y φ hφ m hm => ?_, fun i j l hij hjl => ?_⟩
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    have h := hA x y φ 0 m (fun k => (hφ k 0).2 rfl) hm
    rw [hB, hB, h]
    simp
  · omega

/-- For points off the circles two systems of compatible levels differ by a shift, so that
nothing but the shifts is left free. -/
theorem isLevelShift_sub {z : Finset D.Surface}
    (hz : ∀ p ∈ z, p ∉ ⋃ i, ⋃ c, Set.range (D.curve i c)) {A A' : ∀ i j, D.Generator i j → ℚ}
    (hA : D.IsLevelSystem z A) (hA' : D.IsLevelSystem z A') : D.IsLevelShift (A' - A) :=
  (D.isLevelSystem_iff_isLevelShift_sub hz hA A').1 hA'

/-- A shift depends only on the pairs `i < j`. -/
theorem isLevelShift_congr {c c' : ∀ i j, D.Generator i j → ℚ}
    (h : ∀ i j, i < j → c i j = c' i j) (hc : D.IsLevelShift c) : D.IsLevelShift c' :=
  ⟨fun i j hij x y φ hφ => h i j hij ▸ hc.1 i j hij x y φ hφ,
    fun i j l hij hjl x y v ψ hψ => h i j hij ▸ h j l hjl ▸ h i l (hij.trans hjl) ▸
      hc.2 i j l hij hjl x y v ψ hψ⟩

/-- Compatible levels depend only on the pairs `i < j`. -/
theorem isLevelSystem_congr {z : Finset D.Surface} {A A' : ∀ i j, D.Generator i j → ℚ}
    (h : ∀ i j, i < j → A i j = A' i j) (hA : D.IsLevelSystem z A) : D.IsLevelSystem z A' :=
  ⟨fun i j hij x y φ hφ => h i j hij ▸ hA.1 i j hij x y φ hφ,
    fun i j l hij hjl x y v ψ hψ => h i j hij ▸ h j l hjl ▸ h i l (hij.trans hjl) ▸
      hA.2 i j l hij hjl x y v ψ hψ⟩

/-- For basepoints the zero numbers are compatible levels. -/
theorem isLevelSystem_zero_of_forall_mem_range {z : Finset D.Surface}
    (hz : ∀ p ∈ z, p ∈ Set.range D.w) : D.IsLevelSystem z fun _ _ _ => 0 := by
  refine ⟨fun i j _ x y φ hφ m hm => ?_, fun i j l _ _ x y v ψ hψ m hm => ?_⟩
  · rw [Finset.sum_eq_zero fun p hp => ?_, sub_zero]
    obtain ⟨a, rfl⟩ := hz p hp
    rw [(hφ a _).1 (hm _ hp), Int.cast_zero]
  · rw [Finset.sum_eq_zero fun p hp => ?_, add_zero, sub_zero]
    obtain ⟨a, rfl⟩ := hz p hp
    rw [(hψ a _).1 (hm _ hp), Int.cast_zero]

section Examples

open TorusTripleDiagram (hexagonDiagram trianglePoint secondTrianglePoint)

/-- On the torus triple constants are a shift only when they add. -/
theorem add_eq_of_isLevelShift_torus (a : Fin 3 → Fin 3 → ℚ)
    (h : (hexagonDiagram 1).IsLevelShift fun i j _ => a i j) : a 0 1 + a 1 2 = a 0 2 := by
  obtain ⟨x, y, v, ψ, hψ, -, -⟩ := TorusTripleDiagram.exists_triangleClass
    (a := Set.range ∘ (hexagonDiagram 1).curve 0) (b := Set.range ∘ (hexagonDiagram 1).curve 1)
    (c := Set.range ∘ (hexagonDiagram 1).curve 2) rfl rfl rfl
  exact sub_eq_zero.1 (h.2 0 1 2 (by decide) (by decide) x y v ψ hψ)

/-- The constants `0`, `0`, `1` on the pairs are no shift of the torus triple. -/
theorem not_isLevelShift_torus :
    ¬ (hexagonDiagram 1).IsLevelShift fun i j _ => if i = 0 ∧ j = 2 then 1 else 0 := fun h => by
  simpa using add_eq_of_isLevelShift_torus _ h

/-- A multi-periodic domain of the torus triple that vanishes in the hexagon takes opposite
values on the two triangles. -/
theorem add_eq_zero_of_isMultiPeriodicDomain_torus {φ : AngleTorus → ℤ}
    (hφ : (hexagonDiagram 1).IsMultiPeriodicDomain φ) :
    φ trianglePoint + φ secondTrianglePoint = 0 := by
  have hπ := Real.pi_pos
  have hc : ∀ i m, Set.range (TorusTripleDiagram.curve i m) =
      Set.range (TorusTriple.curve (Equiv.swap 0 1 i)) := fun i m => by
    fin_cases i <;> rfl
  have h := hφ 0
  simp only [Function.comp_apply, Equiv.Perm.coe_one, id_eq, hc, Set.iUnion_const] at h
  have ho : (⋃ j ∈ {j : Fin 3 | j ≠ 0}, Set.range (TorusTriple.curve (Equiv.swap 0 1 j))) =
      TorusTriple.others 1 := by
    ext q
    simp [TorusTriple.others, Fin.exists_fin_succ, Equiv.swap_apply_def]
  rw [ho, Equiv.swap_apply_left] at h
  have hw : φ TorusTripleDiagram.hexagonPoint = 0 := h.2.1 _ (Set.mem_range_self 0)
  have := TorusTriple.crossing_relation h
    (p₀ := trianglePoint) (p₁ := TorusTripleDiagram.hexagonPoint) (p₂ := secondTrianglePoint)
    ⟨_, ⟨by simp; positivity, by simp; positivity, by simp; linarith⟩, rfl⟩
    ⟨_, ⟨by simp; positivity, by simp; linarith, by simp; positivity, by simp; linarith,
      by simp; linarith, by simp; linarith⟩, rfl⟩
    ⟨_, ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩, rfl⟩
  rw [hw] at this
  simpa using this

/-- The two triangles lie in different places. -/
theorem trianglePoint_ne_secondTrianglePoint : trianglePoint ≠ secondTrianglePoint := fun h => by
  have hπ := Real.pi_pos
  have h' : Circle.exp (Real.pi * ⟨1 / 4, 1 / 4⟩ : ℂ).re =
      Circle.exp (Real.pi * ⟨7 / 4, 7 / 4⟩ : ℂ).re := congrArg Prod.fst h
  exact GenusOneDiagrams.exp_ne_exp (by simp; linarith)
    (by simp [abs_lt]; constructor <;> linarith) h'

/-- The points in the two triangles lie off the three circles. -/
theorem trianglePoints_notMem {p : AngleTorus}
    (hp : p = trianglePoint ∨ p = secondTrianglePoint) :
    p ∉ ⋃ i, ⋃ c, Set.range ((hexagonDiagram 1).curve i c) := by
  intro h
  obtain ⟨i, m, hm⟩ := by simpa only [Set.mem_iUnion] using h
  refine TorusTripleDiagram.notMem_range ?_ _ _ hm
  rcases hp with rfl | rfl
  exacts [TorusTripleDiagram.trianglePoint_spec, TorusTripleDiagram.secondTrianglePoint_spec]

open Classical in
/-- One point in each of the two triangles has compatible levels. -/
theorem exists_isLevelSystem_torus :
    ∃ A, (hexagonDiagram 1).IsLevelSystem {trianglePoint, secondTrianglePoint} A :=
  (hexagonDiagram 1).exists_isLevelSystem
    (fun p hp => trianglePoints_notMem (by simpa using hp)) fun φ hφ => by
      rw [Finset.sum_pair trianglePoint_ne_secondTrianglePoint]
      exact add_eq_zero_of_isMultiPeriodicDomain_torus hφ

open Classical in
/-- Compatible levels for one point in each of the two triangles differ by one along the triangle
that holds the first: `A x + A y - A v = 1`. -/
theorem exists_add_sub_eq_one_torus :
    ∃ x y v, ∀ A, (hexagonDiagram 1).IsLevelSystem {trianglePoint, secondTrianglePoint} A →
      A 0 1 x + A 1 2 y - A 0 2 v = 1 := by
  obtain ⟨x, y, v, ψ, hψ, hm, hm'⟩ := TorusTripleDiagram.exists_triangleClass
    (a := Set.range ∘ (hexagonDiagram 1).curve 0) (b := Set.range ∘ (hexagonDiagram 1).curve 1)
    (c := Set.range ∘ (hexagonDiagram 1).curve 2) rfl rfl rfl
  have hne := trianglePoint_ne_secondTrianglePoint
  refine ⟨x, y, v, fun A hA => ?_⟩
  rw [hA.2 0 1 2 (by decide) (by decide) x y v ψ hψ (fun p => if p = trianglePoint then 1 else 0)
    fun p hp => ?_, Finset.sum_pair hne]
  · simp [hne.symm]
  · obtain rfl | rfl : p = trianglePoint ∨ p = secondTrianglePoint := by simpa using hp
    · simpa using (hm 1).2 rfl
    · simpa [hne.symm] using hm'

open Classical in
/-- These levels are no shift; in particular they are not zero. -/
theorem not_isLevelShift_of_isLevelSystem_torus
    {A : ∀ i j, (hexagonDiagram 1).Generator i j → ℚ}
    (hA : (hexagonDiagram 1).IsLevelSystem {trianglePoint, secondTrianglePoint} A) :
    ¬ (hexagonDiagram 1).IsLevelShift A := fun hs => by
  obtain ⟨x, y, v, ψ, hψ, hm, hm'⟩ := TorusTripleDiagram.exists_triangleClass
    (a := Set.range ∘ (hexagonDiagram 1).curve 0) (b := Set.range ∘ (hexagonDiagram 1).curve 1)
    (c := Set.range ∘ (hexagonDiagram 1).curve 2) rfl rfl rfl
  have hne := trianglePoint_ne_secondTrianglePoint
  have h1 := hA.2 0 1 2 (by decide) (by decide) x y v ψ hψ
    (fun p => if p = trianglePoint then 1 else 0) fun p hp => by
      obtain rfl | rfl : p = trianglePoint ∨ p = secondTrianglePoint := by simpa using hp
      · simpa using (hm 1).2 rfl
      · simpa [hne.symm] using hm'
  rw [hs.2 0 1 2 (by decide) (by decide) x y v ψ hψ, Finset.sum_pair hne] at h1
  simp [hne.symm] at h1

/-- On the two-by-two grid the indicator of a generator need not be a shift: a rectangle joins
two different generators. -/
theorem exists_not_isLevelShift_grid :
    ∃ x : (GridPairDiagram.diagram 1).Generator 0 1, ∀ c, c 0 1 x = 1 →
      (∀ y, y ≠ x → c 0 1 y = 0) → ¬ (GridPairDiagram.diagram 1).IsLevelShift c := by
  obtain ⟨x, y, hne, φ, hφ, -⟩ := GridPairDiagram.exists_rectangleClass
    (a := Set.range ∘ (GridPairDiagram.diagram 1).curve 0)
    (b := Set.range ∘ (GridPairDiagram.diagram 1).curve 1) rfl rfl
  exact ⟨x, fun c h1 h0 hc => by
    simpa [h1, h0 y hne.symm] using hc.1 0 1 (by decide) x y φ hφ⟩

open Classical in
/-- The centres of the squares with an `X` of the grid of the unknot have compatible levels. -/
theorem exists_isLevelSystem_grid :
    ∃ A, (GridPairDiagram.diagram 1).IsLevelSystem
      {Grid.squareCentre 2 0 1, Grid.squareCentre 2 1 0} A := by
  refine (GridPairDiagram.diagram 1).exists_isLevelSystem (fun p hp h => ?_) fun φ hφ => ?_
  · obtain ⟨i, m, hm⟩ := by simpa only [Set.mem_iUnion] using h
    have hoff : ∀ a b : Fin 2, Grid.squareCentre 2 a b ∉
        Manifold3.circleSet (Grid.horizontal 2) ∪ Manifold3.circleSet (Grid.vertical 2) :=
      Grid.squareCentre_notMem
    obtain rfl | rfl : p = Grid.squareCentre 2 0 1 ∨ p = Grid.squareCentre 2 1 0 := by
      simpa using hp
    all_goals
      fin_cases i
      · exact hoff _ _ (Or.inl (Set.mem_iUnion.2 ⟨m, hm⟩))
      · exact hoff _ _ (Or.inr (Set.mem_iUnion.2 ⟨m, hm⟩))
  · have h := hφ 0
    rw [show (⋃ j ∈ {j : Fin 2 | j ≠ 0},
        ⋃ c, Set.range ((GridPairDiagram.diagram 1).curve j c)) =
        Manifold3.circleSet (Grid.vertical 2) by
      ext q
      simp [Fin.exists_fin_two, Manifold3.circleSet, GridPairDiagram.circles]] at h
    have hs := Grid.sum_X_eq_sum_O_of_isPeriodicDomain GridPairDiagram.grid two_ne_zero h
    rw [Fin.sum_univ_two, Fin.sum_univ_two] at hs
    have hne : Grid.squareCentre 2 0 1 ≠ Grid.squareCentre 2 1 0 := fun e =>
      absurd (Grid.squareCentre_inj e).1 (by decide)
    rw [Finset.sum_pair hne]
    exact hs.trans (by
      rw [show φ (Grid.squareCentre 2 0 (GridPairDiagram.grid.O 0)) = 0 from h.2.1 _ ⟨0, rfl⟩,
        show φ (Grid.squareCentre 2 1 (GridPairDiagram.grid.O 1)) = 0 from h.2.1 _ ⟨1, rfl⟩,
        add_zero])

open Classical in
/-- Along the rectangle from the transposition to the identity the levels of the centres of the
squares with an `X` drop by one: `A x - A y` is the multiplicity of the disc from `x` to `y`. -/
theorem sub_eq_one_grid {A : ∀ i j, (GridPairDiagram.diagram 1).Generator i j → ℚ}
    (h : (GridPairDiagram.diagram 1).IsLevelSystem
      {Grid.squareCentre 2 0 1, Grid.squareCentre 2 1 0} A) :
    A 0 1 (Grid.gridGenerators 2 (Equiv.swap 0 1)) - A 0 1 (Grid.gridGenerators 2 1) = 1 := by
  obtain ⟨φ, hφ⟩ := Grid.exists_class_cellValue_eq_chain GridPairDiagram.rectangle
  obtain ⟨f, hf⟩ := exists_isDomain φ
  have hne : Grid.squareCentre 2 0 1 ≠ Grid.squareCentre 2 1 0 := fun e =>
    absurd (Grid.squareCentre_inj e).1 (by decide)
  have hfree : IsWFree (Set.range ∘ Grid.horizontal 2) (Set.range ∘ Grid.vertical 2)
      (Grid.whitePoint GridPairDiagram.grid) φ :=
    (hf.isWFree_iff fun i => Grid.squareCentre_notMem i _).2 fun i => by
      show Grid.cellValue 2 f (i, GridPairDiagram.grid.O i) = 0
      rw [hφ f hf]
      revert i
      decide
  have h01 : f (Grid.squareCentre 2 0 1) = 1 :=
    (congrFun (hφ f hf) (0, 1)).trans (by decide)
  have h10 : f (Grid.squareCentre 2 1 0) = 0 :=
    (congrFun (hφ f hf) (1, 0)).trans (by decide)
  refine (h.1 0 1 (by decide) _ _ φ hfree f fun p hp => ?_).trans ?_
  · obtain rfl | rfl : p = Grid.squareCentre 2 0 1 ∨ p = Grid.squareCentre 2 1 0 := by
      simpa using hp
    all_goals exact (hf _ (Grid.squareCentre_notMem _ _) _).2 rfl
  · rw [Finset.sum_pair hne, h01, h10]
    norm_num

end Examples

variable {D} (Δ : MultiAnalyticData D)
  (J : Fin n → Fin n → ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)

/-- What holds for generic families over the triangles keeps holding when it is weakened. -/
theorem holdsForGenericTriangleFamilies_mono {Q Q' : _ → _ → Prop}
    (h : Δ.HoldsForGenericTriangleFamilies J Q) (hQ : ∀ K K', Q K K' → Q' K K') :
    Δ.HoldsForGenericTriangleFamilies J Q' :=
  let ⟨F, hF, hFQ⟩ := h
  ⟨F, hF, fun K K' hK hK' => hQ K K' (hFQ K K' hK hK')⟩

/-- What holds for generic families over the triangles holds with the two choices exchanged. -/
theorem holdsForGenericTriangleFamilies_symm {Q : _ → _ → Prop}
    (h : Δ.HoldsForGenericTriangleFamilies J Q) :
    Δ.HoldsForGenericTriangleFamilies J fun K K' => Q K' K :=
  let ⟨F, hF, hFQ⟩ := h
  ⟨F, hF, fun K K' hK hK' => hFQ K' K hK' hK⟩

/-- Something that holds for generic families over the triangles holds for some choice, compared
with itself; in particular nothing impossible holds. -/
theorem exists_of_holdsForGenericTriangleFamilies {Q : _ → _ → Prop}
    (h : Δ.HoldsForGenericTriangleFamilies J Q) : ∃ K, Q K K := by
  obtain ⟨F, hF, hFQ⟩ := h
  have key : ∀ i j l, ∃ K, i < j → j < l → F i j l K := by
    intro i j l
    by_cases hij : i < j ∧ j < l
    · obtain ⟨⟨K, hK⟩, G, -, hG, hP⟩ := hF i j l hij.1 hij.2 1 le_rfl
      have : Nonempty {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) _ // _} := ⟨⟨K, hK⟩⟩
      obtain ⟨K', hK'⟩ := hG.nonempty
      exact ⟨K'.1, fun _ _ => hP K' hK'⟩
    · exact ⟨fun _ _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hij⟩
  choose K hK using key
  exact ⟨K, hFQ K K hK hK⟩

/-- What holds for generic families over all the triangles of the choice for one triple holds for
a generic family over that triangle, with the paths of its pairs at its three vertices. -/
theorem holdsForGenericTriangleFamily_of_families {i j l : Fin n} (hij : i < j) (hjl : j < l)
    {P : _ → Prop} (h : Δ.HoldsForGenericTriangleFamilies J fun K _ => P (K i j l)) :
    HoldsForGenericTriangleFamily (Set.range ∘ D.curve i) (Set.range ∘ D.curve j)
      (Set.range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) P := by
  classical
  obtain ⟨F, hF, hFQ⟩ := h
  have key : ∀ a b c, ∃ K, a < b → b < c → F a b c K := by
    intro a b c
    by_cases hab : a < b ∧ b < c
    · obtain ⟨⟨K, hK⟩, G, -, hG, hP⟩ := hF a b c hab.1 hab.2 1 le_rfl
      have : Nonempty {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) _ // _} := ⟨⟨K, hK⟩⟩
      obtain ⟨K', hK'⟩ := hG.nonempty
      exact ⟨K'.1, fun _ _ => hP K' hK'⟩
    · exact ⟨fun _ _ => 0, fun h1 h2 => absurd ⟨h1, h2⟩ hab⟩
  choose K₀ hK₀ using key
  intro T hT
  obtain ⟨hne, G, hG, hGd, hGP⟩ := hF i j l hij hjl T hT
  refine ⟨hne, G, hG, hGd, fun L hL => ?_⟩
  have hf : ∀ a b c, a < b → b < c →
      F a b c (if a = i ∧ b = j ∧ c = l then L.1 else K₀ a b c) := fun a b c hab hbc => by
    by_cases e : a = i ∧ b = j ∧ c = l
    · obtain ⟨rfl, rfl, rfl⟩ := e
      simpa using hGP L hL
    · simpa [e] using hK₀ a b c hab hbc
  simpa using hFQ (fun a b c => if a = i ∧ b = j ∧ c = l then L.1 else K₀ a b c) _ hf hf

/-- For two families there is no triangle: a property holds for generic families when it holds
for all choices. -/
theorem holdsForGenericTriangleFamilies_two_iff {E : MultiDiagram 2} (Γ : MultiAnalyticData E)
    (J : Fin 2 → Fin 2 → ℝ → ∀ x : SymmetricProductSpace E.Surface E.d,
      TangentSpace 𝓘(ℝ, Fin E.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin E.d → ℂ) x)
    (Q : _ → _ → Prop) :
    Γ.HoldsForGenericTriangleFamilies J Q ↔ ∀ K K', Q K K' := by
  have hno : ∀ i j l : Fin 2, i < j → j < l → False := fun i j l hij hjl => by omega
  exact ⟨fun ⟨_, _, hFQ⟩ K K' => hFQ K K' (fun i j l h h' => (hno i j l h h').elim)
      fun i j l h h' => (hno i j l h h').elim,
    fun h => ⟨fun _ _ _ _ => True, fun i j l hij hjl => (hno i j l hij hjl).elim,
      fun K K' _ _ => h K K'⟩⟩

/-- For three families generic families over the triangles are generic families over the one
triangle, with the paths of the sides `(0,1)`, `(1,2)`, `(0,2)` at its three vertices. -/
theorem holdsForGenericTriangleFamilies_three_iff {E : MultiDiagram 3}
    (Γ : MultiAnalyticData E)
    (J : Fin 3 → Fin 3 → ℝ → ∀ x : SymmetricProductSpace E.Surface E.d,
      TangentSpace 𝓘(ℝ, Fin E.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin E.d → ℂ) x)
    (P : _ → Prop) :
    Γ.HoldsForGenericTriangleFamilies J (fun K _ => P (K 0 1 2)) ↔
      HoldsForGenericTriangleFamily (Set.range ∘ E.curve 0) (Set.range ∘ E.curve 1)
        (Set.range ∘ E.curve 2) Γ.marked Γ.nearDiagonal Γ.metric (J 0 1) (J 1 2) (J 0 2) P := by
  have hone : ∀ i j l : Fin 3, i < j → j < l → i = 0 ∧ j = 1 ∧ l = 2 := fun i j l hij hjl => by
    omega
  constructor
  · rintro ⟨F, hF, hFQ⟩ T hT
    obtain ⟨hne, G, hG, hGd, hGP⟩ := hF 0 1 2 (by decide) (by decide) T hT
    refine ⟨hne, G, hG, hGd, fun K hK => ?_⟩
    exact hFQ (fun _ _ _ => K.1) (fun _ _ _ => K.1)
      (fun i j l hij hjl => by obtain ⟨rfl, rfl, rfl⟩ := hone i j l hij hjl; exact hGP K hK)
      (fun i j l hij hjl => by obtain ⟨rfl, rfl, rfl⟩ := hone i j l hij hjl; exact hGP K hK)
  · exact fun h => ⟨fun _ _ _ => P,
      fun i j l hij hjl => by obtain ⟨rfl, rfl, rfl⟩ := hone i j l hij hjl; exact h,
      fun K _ hK _ => hK 0 1 2 (by decide) (by decide)⟩

/-- With the complex structure at all vertices something does hold for generic families. -/
theorem holdsForGenericTriangleFamilies_complexStructure :
    Δ.HoldsForGenericTriangleFamilies (fun _ _ _ _ =>
      ((Complex.I • ContinuousLinearMap.id ℂ (Fin D.d → ℂ)).restrictScalars ℝ :
        (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ))) fun _ _ => True := by
  obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
  refine ⟨fun _ _ _ _ => True, fun i j l _ _ T _ => ⟨⟨fun _ _ =>
    ((Complex.I • ContinuousLinearMap.id ℂ (Fin D.d → ℂ)).restrictScalars ℝ :
      (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)),
    (ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_snd).contMDiffOn,
    fun _ _ => ⟨TorusData.isNearlySymmetric_of_data (hJ i j).1,
      TorusData.isNearlySymmetric_of_data (hJ j l).1⟩,
    fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    Set.univ, IsGδ.univ, dense_univ, fun _ _ => trivial⟩, fun _ _ _ _ => trivial⟩

/-- With zero paths at the vertices nothing holds for generic families over the triangles of
three families, whose data exist. -/
theorem not_holdsForGenericTriangleFamilies_zero_torus :
    ∃ Γ : MultiAnalyticData (TorusTripleDiagram.hexagonDiagram 1),
      ∀ Q, ¬ Γ.HoldsForGenericTriangleFamilies (fun _ _ _ _ => 0) Q := by
  obtain ⟨Γ⟩ := nonempty_multiAnalyticData (TorusTripleDiagram.hexagonDiagram 1)
  exact ⟨Γ, fun Q ⟨F, hF, _⟩ =>
    not_holdsForGenericTriangleFamily_zero one_pos _ _ _ _ _ _ _ (hF 0 1 2 (by decide) (by decide))⟩

/-- With the complex structure at the first two vertices and zero at the third, where the path of
the pair `(0, 2)` stands, nothing holds for generic families over the triangle. -/
theorem not_holdsForGenericTriangleFamilies_zero_third_torus :
    ∃ Γ : MultiAnalyticData (TorusTripleDiagram.hexagonDiagram 1),
      ∀ Q, ¬ Γ.HoldsForGenericTriangleFamilies (fun i j _ _ => if i = 0 ∧ j = 2 then 0 else
        ((Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ :
          (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))) Q := by
  obtain ⟨Γ⟩ := nonempty_multiAnalyticData (TorusTripleDiagram.hexagonDiagram 1)
  refine ⟨Γ, fun Q ⟨F, hF, _⟩ => ?_⟩
  obtain ⟨⟨K, -, hsym, -, -, hout⟩, -⟩ := hF 0 1 2 (by decide) (by decide) 1 le_rfl
  have hexp : Real.exp Real.pi < 199 := by
    have h1 : Real.exp Real.pi ≤ Real.exp 5 :=
      Real.exp_le_exp.2 (by linarith [Real.pi_le_four])
    have h5 : Real.exp 5 = Real.exp 1 ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
    have := pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num : (_ : ℝ) < 2.75))
      (Real.exp_pos 1).le (n := 5) (by norm_num)
    norm_num at this
    linarith
  set z : ℂ := ((99 / 100 : ℝ) : ℂ) * Complex.I with hz
  have hz1 : z ∈ puncturedTriangle := by
    refine ⟨mem_closedBall_zero_iff.2 (by simp [hz]; norm_num), ?_⟩
    simp [hz, Complex.ext_iff]
    norm_num
  have e1 : 1 + Complex.I * z = ((1 / 100 : ℝ) : ℂ) := by
    rw [hz]; apply Complex.ext <;> simp; norm_num
  have e2 : 1 - Complex.I * z = ((199 / 100 : ℝ) : ℂ) := by
    rw [hz]; apply Complex.ext <;> simp; norm_num
  have hz2 : z ∈ outgoingEnd 1 := by
    show Real.exp (Real.pi * 1) * _ < _
    rw [e1, e2, Complex.norm_real, Complex.norm_real, mul_one]
    norm_num
    linarith
  obtain ⟨⟨-, ⟨hK, -⟩, -⟩, -⟩ := hsym z hz1
  have h0 := hK 0 (Set.left_mem_Icc.2 zero_le_one)
    (SymmetricProductSpace.mk fun _ => TorusTripleDiagram.hexagonPoint) fun _ => (1 : ℂ)
  rw [hout z hz1 hz2] at h0
  have h1 : (0 : Fin 1 → ℂ) = -fun _ => (1 : ℂ) := h0
  simpa using congrFun h1 0

end

end FloerAnalysis.TriangleLevelsTests
