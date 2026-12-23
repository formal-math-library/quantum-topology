/-
The two maps of a winding triple onto the lines of a hook.
-/
import Canon.Lemmas.FloerAnalysis.CLS.MultiplicityExistence
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.SURG.HookGlue
import Canon.Lemmas.FloerAnalysis.SURG.KnotRow
import Canon.Lemmas.FloerAnalysis.SURG.SelectedMap
import Canon.Lemmas.FloerAnalysis.SURG.WindingTriple

/-!
# From the triangle counts of a winding triple to the hook

In the triple with the basepoint `w` the triangles with multiplicity `t - A v` at `z` give a chain
map from the surgered diagram to the column, in the triple with the basepoint `z` those with
multiplicity `A v - t` at `w` give one to the row.  Where `A v = t` both count the same triangles.
So on a class of generators on which their leading parts are odd and the others go down, they glue
to an isomorphism of its homology with that of the hook of `t`.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.HasSelectedCounts`: what is used of the counts.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.pair_hatDifferential_eq`: one complex of the surgery.
* `FloerAnalysis.Surgery.WindingFrame.HasSelectedCounts.nonempty_classHomology_equiv_hook`:
  the isomorphism.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct
open HeegaardFloer KnotFloer Set Manifold3 Finsupp

namespace FloerAnalysis.Surgery

/-- A component of a map that keeps the label, extended by zero, is the map. -/
theorem mapDomain_levelComponent {X L : Type*} {lab : X → L} {l : L}
    {δ : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
    (hlab : ∀ x y, δ (single x 1) y ≠ 0 → lab y = lab x) (x : {x // lab x ∈ ({l} : Set L)}) :
    (levelComponent lab lab {l} δ (single x 1)).mapDomain Subtype.val = δ (single (x : X) 1) := by
  ext y
  by_cases hy : lab y ∈ ({l} : Set L)
  · rw [show y = Subtype.val (⟨y, hy⟩ : {x // lab x ∈ ({l} : Set L)}) from rfl,
      mapDomain_apply Subtype.val_injective, levelComponent_single]
  · rw [mapDomain_of_notMem_range _ _ (by rintro ⟨⟨z, hz⟩, rfl⟩; exact hy hz), eq_comm]
    by_contra hne
    exact hy (show lab y = l from (hlab _ _ hne).trans x.2)

/-- Two maps that agree on the basis along an injection agree. -/
theorem apply_mapDomain_eq {Y Z : Type*} (D : (Z →₀ ZMod 2) →ₗ[ZMod 2] (Z →₀ ZMod 2))
    (δ : (Y →₀ ZMod 2) →ₗ[ZMod 2] (Y →₀ ZMod 2)) (pos : Y → Z) (q : Z) (g : Y)
    (h : ∀ y, D (single (pos y) 1) q = δ (single y 1) g) (u : Y →₀ ZMod 2) :
    D (u.mapDomain pos) q = δ u g := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [mapDomain_add, map_add, Finsupp.add_apply, hu, hv]
  | single y c =>
    rw [mapDomain_single, ← smul_single_one, map_smul, ← smul_single_one y c, map_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, h]

section Column

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] (q : (Fin d → S) → X) (a b : Fin d → Set S) (w : S)
  (J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)

/-- **The column.**  Where the index of a class of index one is its only one, the entry of the
full differential between two elements of one place is that of the hat differential. -/
theorem infinityDifferential_column_eq [Finite ↥(torus.model q a ∩ torus.model q b)]
    (x y : ↥(torus.model q a ∩ torus.model q b))
    (hfin : Finite (MinusDifferential.IndexOneDiscs q a b J (x : X) (y : X)))
    (huniq : ∀ φ : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X),
      HasClassMaslovIndex q a b φ 1 → ∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) :
    infinityDifferential (minusDifferential.model q a b (fun _ : Fin 1 => w) J)
        (single (x, (0 : ℤ)) 1) (y, 0) =
      hatFloerDifferential q a b (fun _ : Fin 1 => w) (fun _ => w) J (single x 1) y := by
  set P : WhitneyClass (torus.model q a) (torus.model q b) (x : X) (y : X) → Prop := fun φ =>
    (∀ μ, HasClassMaslovIndex q a b φ μ → μ = 1) ∧
      ∀ (_ : Fin 1) (n : ℤ), HasClassMultiplicity q a b w φ n ↔ n = 0
  have hfinP : Finite (Σ φ : {φ // HasClassMaslovIndex q a b φ 1 ∧ P φ},
      unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model q a) (torus.model q b)
        (x : X) (y : X) φ.1) := by
    refine Finite.of_injective
      (fun p => (⟨⟨p.1.1, p.1.2.1⟩, p.2⟩ : MinusDifferential.IndexOneDiscs q a b J (x : X) (y : X)))
      ?_
    rintro ⟨⟨φ, hφ⟩, O⟩ ⟨⟨φ', hφ'⟩, O'⟩ h
    cases h
    rfl
  rw [HatDifferential.single_apply, HatDifferential.diskCount_eq_natCard (P := P) hfinP,
    show ((y, (0 : ℤ)) : _ × ℤ) = (y, (0 : ℤ) - ((0 : ℕ) : ℤ)) by simp,
    infinityDifferential_single_apply_sub, MinusDifferential.coeff_single_apply hfin]
  exact congrArg Nat.cast (Nat.card_congr
    { toFun := fun p => ⟨⟨p.1.1, p.1.2.1, huniq _ p.1.2.1,
        fun i n => (p.1.2.2.2 i n).trans (by simp)⟩, p.2⟩
      invFun := fun p => ⟨⟨p.1.1, p.1.2.1, huniq _ p.1.2.1,
        fun i n => (p.1.2.2.2 i n).trans (by simp)⟩, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl })

end Column

/-- A class of discs of a multi-diagram has one multiplicity at a point off the circles. -/
theorem existsUnique_multiplicity {n : ℕ} (D : MultiDiagram n) {p : D.Surface}
    (hp : p ∉ ⋃ m, familySet D.curve m) {i j : Fin n} {x y : D.Generator i j}
    (φ : D.DiscClass x y) :
    ∃! m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve i) (range ∘ D.curve j)
      p φ m :=
  CLS.existsUnique_hasClassMultiplicity (D.notMem_circle hp i) (D.notMem_circle hp j) φ

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) (a b : ℕ)

/-- The two basepoints are off all the circles of the triple. -/
theorem points_notMem_familySet :
    F.wPoint ∉ ⋃ m, familySet (F.tripleW a b).curve m ∧
      F.zPoint ∉ ⋃ m, familySet (F.tripleW a b).curve m :=
  ⟨(F.tripleW a b).w_notMem_familySet ⟨0, one_pos⟩,
    (F.tripleZ a b).w_notMem_familySet ⟨0, one_pos⟩⟩

/-- A class of discs of the surgered diagram has one multiplicity at both basepoints. -/
theorem hasClassMultiplicity_wPoint_iff {x y : (F.tripleW a b).Generator 0 1}
    (φ : (F.tripleW a b).DiscClass x y) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.winding a b)
        F.wPoint φ n ↔
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.winding a b)
        F.zPoint φ n := by
  have hset : (⋃ k, range (F.lower k) ∪ range (F.winding a b k)) =
      circleSet F.lower ∪ circleSet (F.winding a b) := iUnion_union_distrib _ _
  have hcl : ∀ {c : Fin d → Circle → S}, CurveFamily.IsCurveFamily c → ∀ k, IsClosed (range (c k)) :=
    fun hc k => (isCompact_range (hc.continuous k)).isClosed
  have hz : F.zPoint ∈ (circleSet F.lower ∪ circleSet (F.winding a b))ᶜ := fun h => by
    rcases h with h | h
    · exact F.notMem_lower (by norm_num) h
    · exact F.notMem_winding a b (by norm_num) h
  have hw : F.wPoint ∈ (circleSet F.lower ∪ circleSet (F.winding a b))ᶜ :=
    connectedComponentIn_subset _ _ (F.mem_connectedComponentIn_zPoint a b)
  have key : ∀ {p q : S}, p ∈ (circleSet F.lower ∪ circleSet (F.winding a b))ᶜ →
      q ∈ connectedComponentIn (circleSet F.lower ∪ circleSet (F.winding a b))ᶜ p → ∀ {n : ℤ},
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.winding a b)
        p φ n →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.winding a b)
        q φ n := fun hp hq _ h =>
    CLS.hasClassMultiplicity_of_mem_connectedComponentIn (hcl F.isCurveFamily_lower)
      (hcl (F.isCurveFamily_winding a b)) (by simp only [hset]; exact hp)
      (by simp only [hset]; exact hq) h
  exact ⟨key hw (connectedComponentIn_eq (F.mem_connectedComponentIn_zPoint a b) ▸
    mem_connectedComponentIn hz), key hz (F.mem_connectedComponentIn_zPoint a b)⟩

/-- The surgered diagrams with either basepoint have one hat complex. -/
theorem pair_hatDifferential_eq
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) :
    ((F.tripleZ a b).pair 0 1 (by decide)).hatDifferential J =
      ((F.tripleW a b).pair 0 1 (by decide)).hatDifferential J := by
  change hatFloerDifferential SymmetricProductSpace.mk (range ∘ F.lower)
      (range ∘ F.winding a b) (fun _ : Fin 1 => F.zPoint) (fun _ : Fin 1 => F.zPoint) J =
    hatFloerDifferential SymmetricProductSpace.mk (range ∘ F.lower)
      (range ∘ F.winding a b) (fun _ : Fin 1 => F.wPoint) (fun _ : Fin 1 => F.wPoint) J
  refine congrArg (linearCombination (ZMod 2)) (funext fun x => ?_)
  refine finsum_congr fun y => congrArg _ (congrArg (diskCount _ _ _ J _ _) (funext fun φ => ?_))
  have hiff := F.hasClassMultiplicity_wPoint_iff a b (x := x) (y := y) φ
  exact propext (and_congr Iff.rfl (forall_congr' fun _ => and_congr
    (forall_congr' fun n => iff_congr (hiff n).symm Iff.rfl)
    (forall_congr' fun n => iff_congr (hiff n).symm Iff.rfl)))

variable (A : (F.tripleW a b).Generator 0 2 → ℤ) (t : ℤ)

/-- The triangles of the column: multiplicity `t - A v` at `z`. -/
abbrev columnSelection (x : (F.tripleW a b).Generator 0 1) (y : (F.tripleW a b).Generator 1 2)
    (v : (F.tripleW a b).Generator 0 2) (ψ : (F.tripleW a b).TriClass x y v) : Prop :=
  pointSelection (F.tripleW a b) F.zPoint (i := 0) (j := 1) (l := 2) (fun v => t - A v) x y v ψ

/-- The triangles of the row: multiplicity `A v - t` at `w`. -/
abbrev rowSelection (x : (F.tripleZ a b).Generator 0 1) (y : (F.tripleZ a b).Generator 1 2)
    (v : (F.tripleZ a b).Generator 0 2) (ψ : (F.tripleZ a b).TriClass x y v) : Prop :=
  pointSelection (F.tripleZ a b) F.wPoint (i := 0) (j := 1) (l := 2) (fun v => A v - t) x y v ψ

/-- The counts of the winding triples for the levels `A`, the class `t`, the paths `Jab`, `Jbc`,
`Jac`, the spaces `M` of triangles and the second vertex `θ` have the properties that the hook
needs. -/
structure HasSelectedCounts
    (Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (M : ∀ x y v, (F.tripleW a b).TriClass (i := 0) (j := 1) (l := 2) x y v → Type)
    (θ : (F.tripleW a b).Generator 1 2) : Prop where
  /-- The levels are those of the discs of the knot's diagram. -/
  level : ∀ x y (φ : (F.tripleW a b).DiscClass (i := 0) (j := 2) x y) (m n : ℤ),
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) F.wPoint
      φ m →
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) F.zPoint
      φ n → n - m = A x - A y
  /-- The discs of the winding family and the cores have one multiplicity at both basepoints. -/
  level_theta : ∀ y y' (φ : (F.tripleW a b).DiscClass (i := 1) (j := 2) y y') (m n : ℤ),
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.winding a b) (range ∘ F.core)
      F.wPoint φ m →
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.winding a b) (range ∘ F.core)
      F.zPoint φ n → n = m
  /-- The knot's diagram has finitely many discs of index one. -/
  finite_knot : ∀ x y : (F.tripleW a b).Generator 0 2, Finite (MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) Jac x.1 y.1)
  /-- A disc of the knot's diagram is non-negative at `w`. -/
  nonneg_knot : ∀ (x y : (F.tripleW a b).Generator 0 2)
    (φ : (F.tripleW a b).DiscClass (i := 0) (j := 2) x y),
    Nonempty (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) Jac (torus (range ∘ F.lower))
      (torus (range ∘ F.core)) x.1 y.1 φ) →
    ∀ m, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core)
      F.wPoint φ m → 0 ≤ m
  /-- The triangles are non-negative at the basepoints. -/
  nonneg : ∀ x y v (ψ : (F.tripleW a b).TriClass x y v), Nonempty (M x y v ψ) →
    ∀ m, IsTriangleMultiplicity (S := (F.tripleW a b).Surface) F.wPoint ψ m ∨
      IsTriangleMultiplicity (S := (F.tripleW a b).Surface) F.zPoint ψ m → 0 ≤ m
  /-- The counted discs are finitely many. -/
  finite_discs : (∀ x x', Finite ((F.tripleW a b).DiscPoints Jab (i := 0) (j := 1) x x')) ∧
    (∀ x x', Finite ((F.tripleZ a b).DiscPoints Jab (i := 0) (j := 1) x x')) ∧
    (∀ y y', Finite ((F.tripleW a b).DiscPoints Jbc (i := 1) (j := 2) y y')) ∧
    ∀ y y', Finite ((F.tripleZ a b).DiscPoints Jbc (i := 1) (j := 2) y y')
  /-- The counted triangles are finitely many. -/
  finite_triangles :
    (∀ x y v, Finite ((F.tripleW a b).TrianglePoints (F.columnSelection a b A t) 0 M x y v)) ∧
    ∀ x y v, Finite ((F.tripleZ a b).TrianglePoints (F.rowSelection a b A t) 0 M x y v)
  /-- The ends of the selected classes of the column are even. -/
  even_column : ∀ x y v (k : (F.tripleW a b).TriClass (i := 0) (j := 1) (l := 2) x y v),
    IsWFreeTriangle (F.tripleW a b).w k →
    IsTriangleIndex (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1)
      (range ∘ (F.tripleW a b).curve 2) k 1 → F.columnSelection a b A t x y v k →
    (Nat.card {u // (F.tripleW a b).breakingClass Jab Jbc Jac (F.columnSelection a b A t) 0 M
      u = k} : ZMod 2) = 0
  /-- The ends of the selected classes of the row are even. -/
  even_row : ∀ x y v (k : (F.tripleZ a b).TriClass (i := 0) (j := 1) (l := 2) x y v),
    IsWFreeTriangle (F.tripleZ a b).w k →
    IsTriangleIndex (range ∘ (F.tripleZ a b).curve 0) (range ∘ (F.tripleZ a b).curve 1)
      (range ∘ (F.tripleZ a b).curve 2) k 1 → F.rowSelection a b A t x y v k →
    (Nat.card {u // (F.tripleZ a b).breakingClass Jab Jbc Jac (F.rowSelection a b A t) 0 M
      u = k} : ZMod 2) = 0
  /-- The second vertex is a cycle with either basepoint. -/
  cycle : ((F.tripleW a b).pair 1 2 (by decide)).hatDifferential Jbc (single θ 1) = 0 ∧
    ((F.tripleZ a b).pair 1 2 (by decide)).hatDifferential Jbc (single θ 1) = 0

variable {F a b A t}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {M : ∀ x y v, (F.tripleW a b).TriClass (i := 0) (j := 1) (l := 2) x y v → Type}
  {θ : (F.tripleW a b).Generator 1 2}

namespace HasSelectedCounts

variable (h : F.HasSelectedCounts a b A t Jab Jbc Jac M θ)

include h

/-- The counted discs of the knot's diagram are finitely many, with either basepoint. -/
theorem finite_discPoints :
    (∀ x y, Finite ((F.tripleW a b).DiscPoints Jac (i := 0) (j := 2) x y)) ∧
      ∀ x y, Finite ((F.tripleZ a b).DiscPoints Jac (i := 0) (j := 2) x y) := by
  constructor <;> intro x y <;>
  · have := h.finite_knot x y
    refine Finite.of_injective
      (fun p => (⟨⟨p.1.1, p.1.2.2⟩, p.2⟩ : MinusDifferential.IndexOneDiscs
        SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) Jac x.1 y.1)) ?_
    rintro ⟨⟨φ, hφ⟩, O⟩ ⟨⟨φ', hφ'⟩, O'⟩ e
    cases e
    rfl

/-- The map onto the column. -/
theorem exists_columnMap :
    ∃ P : ((F.tripleW a b).Generator 0 1 →₀ ZMod 2) →ₗ[ZMod 2]
        ((F.tripleW a b).Generator 0 2 →₀ ZMod 2),
      (∀ x v, P (single x 1) v = (Nat.card
        ((F.tripleW a b).TrianglePoints (F.columnSelection a b A t) 0 M x θ v) : ZMod 2)) ∧
      ((F.tripleW a b).pair 0 2 (by decide)).hatDifferential Jac ∘ₗ P =
        P ∘ₗ ((F.tripleW a b).pair 0 1 (by decide)).hatDifferential Jab := by
  obtain ⟨hw, hz⟩ := F.points_notMem_familySet a b
  have := h.finite_discs.1
  have := h.finite_discs.2.2.1
  have := h.finite_discPoints.1
  have := h.finite_triangles.1
  refine exists_selectedMap (by decide) (by decide) (by decide)
    (isSpliceInvariant_pointSelection hz (fun x x' φ hφ => ?_) (fun y y' φ hφ => ?_)
      fun v' v φ hφ => ?_) h.even_column h.cycle.1
  · exact (F.hasClassMultiplicity_wPoint_iff a b φ 0).1 ((hφ ⟨0, one_pos⟩ 0).2 rfl)
  · obtain ⟨n, hn, -⟩ := existsUnique_multiplicity (F.tripleW a b) hz φ
    exact h.level_theta y y' φ 0 n ((hφ ⟨0, one_pos⟩ 0).2 rfl) hn ▸ hn
  · obtain ⟨n, hn, -⟩ := existsUnique_multiplicity (F.tripleW a b) hz φ
    have := h.level v' v φ 0 n ((hφ ⟨0, one_pos⟩ 0).2 rfl) hn
    exact (show n = t - A v - (t - A v') by omega) ▸ hn

/-- The map onto the row. -/
theorem exists_rowMap :
    ∃ P : ((F.tripleW a b).Generator 0 1 →₀ ZMod 2) →ₗ[ZMod 2]
        ((F.tripleW a b).Generator 0 2 →₀ ZMod 2),
      (∀ x v, P (single x 1) v = (Nat.card
        ((F.tripleZ a b).TrianglePoints (F.rowSelection a b A t) 0 M x θ v) : ZMod 2)) ∧
      ((F.tripleZ a b).pair 0 2 (by decide)).hatDifferential Jac ∘ₗ P =
        P ∘ₗ ((F.tripleW a b).pair 0 1 (by decide)).hatDifferential Jab := by
  obtain ⟨hw, hz⟩ := F.points_notMem_familySet a b
  have := h.finite_discs.2.1
  have := h.finite_discs.2.2.2
  have := h.finite_discPoints.2
  have := h.finite_triangles.2
  rw [← F.pair_hatDifferential_eq a b Jab]
  refine exists_selectedMap (D := F.tripleZ a b) (i := 0) (j := 1) (l := 2) (by decide)
    (by decide) (by decide)
    (isSpliceInvariant_pointSelection hw (fun x x' φ hφ => ?_) (fun y y' φ hφ => ?_)
      fun v' v φ hφ => ?_) h.even_row h.cycle.2
  · exact (F.hasClassMultiplicity_wPoint_iff a b φ 0).2 ((hφ ⟨0, one_pos⟩ 0).2 rfl)
  · obtain ⟨n, hn, -⟩ := existsUnique_multiplicity (F.tripleW a b) hw φ
    exact (h.level_theta y y' φ n 0 hn ((hφ ⟨0, one_pos⟩ 0).2 rfl)).symm ▸ hn
  · obtain ⟨n, hn, -⟩ := existsUnique_multiplicity (F.tripleW a b) hw φ
    have := h.level v' v φ n 0 hn ((hφ ⟨0, one_pos⟩ 0).2 rfl)
    exact (show n = A v - t - (A v' - t) by omega) ▸ hn

omit h in
/-- At the level `t` the two maps count the same triangles. -/
theorem natCard_column_eq_row (x : (F.tripleW a b).Generator 0 1)
    (v : (F.tripleW a b).Generator 0 2) (hv : A v = t) :
    Nat.card ((F.tripleW a b).TrianglePoints (F.columnSelection a b A t) 0 M x θ v) =
      Nat.card ((F.tripleZ a b).TrianglePoints (F.rowSelection a b A t) 0 M x θ v) := by
  obtain ⟨hw, hz⟩ := F.points_notMem_familySet a b
  have hu : ∀ {p : S}, p ∉ (⋃ m, familySet (F.tripleW a b).curve m) →
      ∀ ψ : (F.tripleW a b).TriClass x θ v,
      (∀ _ : Fin 1, ∀ n, IsTriangleMultiplicity (S := (F.tripleW a b).Surface) p ψ n ↔ n = 0) ↔
        IsTriangleMultiplicity (S := (F.tripleW a b).Surface) p ψ 0 := fun hp ψ =>
    ⟨fun e => (e 0 0).2 rfl, fun e _ n =>
      ⟨fun hn => (existsUnique_isTriangleMultiplicity ((F.tripleW a b).notMem_circle hp 0)
        ((F.tripleW a b).notMem_circle hp 1) ((F.tripleW a b).notMem_circle hp 2) ψ).unique hn e,
        fun hn => hn ▸ e⟩⟩
  refine Nat.card_congr
    { toFun := fun u => ⟨⟨u.1.1, (hu hz _).2 ?_, u.1.2.2.1, ?_⟩, u.2⟩
      invFun := fun u => ⟨⟨u.1.1, (hu hw _).2 ?_, u.1.2.2.1, ?_⟩, u.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  · exact (iff_of_eq (congrArg _ (show t - A v = 0 by omega))).1 u.1.2.2.2
  · exact (iff_of_eq (congrArg _ (show A v - t = 0 by omega))).2 ((hu hw _).1 u.1.2.1)
  · exact (iff_of_eq (congrArg _ (show A v - t = 0 by omega))).1 u.1.2.2.2
  · exact (iff_of_eq (congrArg _ (show t - A v = 0 by omega))).2 ((hu hz _).1 u.1.2.1)

/-- An entry of the full differential between two elements of one place is the hat differential
at `w`. -/
theorem infinityDifferential_column_apply
    (u : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) →₀ ZMod 2)
    (g : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) :
    infinityDifferential
        (minusDifferential (range ∘ F.lower) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint) Jac)
        (u.mapDomain fun y => (y, (0 : ℤ))) (g, 0) =
      hatFloerDifferential SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core)
        (fun _ : Fin 1 => F.wPoint) (fun _ : Fin 1 => F.wPoint) Jac u g := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ F.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ F.core)) :=
    ((F.tripleW a b).pair 0 2 (by decide)).finite_generator
  exact apply_mapDomain_eq _ _ _ _ g (fun y => infinityDifferential_column_eq
    SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) F.wPoint Jac y g
    (h.finite_knot y g) fun φ hφ μ hμ => (DiagramClasses.existsUnique_hasClassMaslovIndex
      F.isCurveFamily_lower F.isCurveFamily_core F.crosses_lower_core φ).unique hμ hφ) u

/-- An entry of the full differential between two elements of the row of `t` is the hat
differential at `z`. -/
theorem infinityDifferential_row_apply
    (u : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core)) →₀ ZMod 2)
    (g : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ F.core))) :
    infinityDifferential
        (minusDifferential (range ∘ F.lower) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint) Jac)
        (u.mapDomain fun y => (y, t - A y)) (g, t - A g) =
      hatFloerDifferential SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core)
        (fun _ : Fin 1 => F.zPoint) (fun _ : Fin 1 => F.zPoint) Jac u g := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ F.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ F.core)) :=
    ((F.tripleW a b).pair 0 2 (by decide)).finite_generator
  have hoff : ∀ {r : ℝ}, |r| < 1 → r ≠ 0 →
      (∀ k, F.band F.μ (F.s₀, r) ∉ range (F.lower k)) ∧
        ∀ k, F.band F.μ (F.s₀, r) ∉ range (F.core k) := fun hr h0 =>
    ⟨fun k hk => F.notMem_lower hr (mem_iUnion.2 ⟨k, hk⟩),
      fun k hk => F.notMem_core hr h0 (mem_iUnion.2 ⟨k, hk⟩)⟩
  refine apply_mapDomain_eq _ _ _ _ g (fun y => ?_) u
  refine infinityDifferential_row_eq SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core)
    F.wPoint F.zPoint Jac A t y g (h.finite_knot y g) fun φ _ hφ => ?_
  obtain ⟨hwl, hwc⟩ := hoff (r := -(1 / 4)) (by norm_num) (by norm_num)
  obtain ⟨hzl, hzc⟩ := hoff (r := 1 / 4) (by norm_num) (by norm_num)
  obtain ⟨m, hm, hmu⟩ := CLS.existsUnique_hasClassMultiplicity hwl hwc φ
  obtain ⟨n, hn, hnu⟩ := CLS.existsUnique_hasClassMultiplicity hzl hzc φ
  exact ⟨m, n, h.nonneg_knot y g φ hφ m hm, fun l => ⟨hmu l, fun e => e ▸ hm⟩,
    fun l => ⟨hnu l, fun e => e ▸ hn⟩, h.level y g φ m n hm hn⟩

/-- **The hook of `t`.**  On a class with odd leading counts, off which the other counted pairs go
down, the homology of the surgered diagram is that of the hook. -/
theorem nonempty_classHomology_equiv_hook {L : Type*} {lab : (F.tripleW a b).Generator 0 1 → L}
    {l : L} (hlab : ∀ x y, ((F.tripleW a b).pair 0 1 (by decide)).hatDifferential Jab
      (single x 1) y ≠ 0 → lab y = lab x)
    (e : {x // lab x ∈ ({l} : Set L)} ≃ (F.tripleW a b).Generator 0 2)
    (diag : ∀ x, ((if A (e x) ≤ t then
        Nat.card ((F.tripleW a b).TrianglePoints (F.columnSelection a b A t) 0 M x.1 θ (e x))
      else Nat.card ((F.tripleZ a b).TrianglePoints (F.rowSelection a b A t) 0 M x.1 θ (e x))) :
        ZMod 2) = 1)
    {R : {x // lab x ∈ ({l} : Set L)} → {x // lab x ∈ ({l} : Set L)} → Prop}
    (offDiag : ∀ x y, x ≠ y → ((if A (e y) ≤ t then
        Nat.card ((F.tripleW a b).TrianglePoints (F.columnSelection a b A t) 0 M x.1 θ (e y))
      else Nat.card ((F.tripleZ a b).TrianglePoints (F.rowSelection a b A t) 0 M x.1 θ (e y))) :
        ZMod 2) ≠ 0 → R x y)
    (acyclic : ∀ x, ¬ Relation.TransGen R x x)
    (fil : ∀ p q, infinityDifferential
        (minusDifferential (range ∘ F.lower) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint) Jac)
        (single p 1) q ≠ 0 → q.2 ≤ p.2 ∧ q.2 + A q.1 ≤ p.2 + A p.1) :
    Nonempty (differentialHomology (levelComponent lab lab {l}
        (((F.tripleW a b).pair 0 1 (by decide)).hatDifferential Jab)) ≃ₗ[ZMod 2]
      differentialHomology (projection (infinityDifferential
          (minusDifferential (range ∘ F.lower) (range ∘ F.core) (fun _ : Fin 1 => F.wPoint) Jac))
        {q | max q.2 (q.2 + A q.1 - t) = 0} {q | max q.2 (q.2 + A q.1 - t) = 0})) := by
  obtain ⟨hw, hz⟩ := F.points_notMem_familySet a b
  have : Finite ((F.tripleW a b).Generator 0 2) :=
    ((F.tripleW a b).pair 0 2 (by decide)).finite_generator
  obtain ⟨Q, hQ, hQd⟩ := h.exists_columnMap
  obtain ⟨Q', hQ', hQ'd⟩ := h.exists_rowMap
  let ι := lmapDomain (ZMod 2) (ZMod 2)
    (Subtype.val : {x // lab x ∈ ({l} : Set L)} → (F.tripleW a b).Generator 0 1)
  have hι : ∀ x, ι (single x 1) = single x.1 1 := fun x => by
    simp [ι, lmapDomain_apply, mapDomain_single]
  refine nonempty_classHomology_equiv_hook_of_twoMaps (A := A) (s := t) (R := R) e (Q ∘ₗ ι)
    (Q' ∘ₗ ι) fil (fun x g hne => ?_) (fun x g hne => ?_) (fun x g hg => ?_) (fun x => ?_)
    (fun x y hxy hne => offDiag x y hxy ?_) acyclic (fun x g _ => ?_) fun x g _ => ?_
  · rw [LinearMap.comp_apply, hι, hQ] at hne
    have := nonneg_of_natCard_ne_zero (fun ψ hψ m hm => h.nonneg _ _ _ ψ hψ m (Or.inr hm)) hne
    omega
  · rw [LinearMap.comp_apply, hι, hQ'] at hne
    have := nonneg_of_natCard_ne_zero (D := F.tripleZ a b) (i := 0) (j := 1) (l := 2)
      (fun ψ hψ m hm => h.nonneg _ _ _ ψ hψ m (Or.inl hm)) hne
    omega
  · simp only [LinearMap.comp_apply, hι, hQ, hQ', natCard_column_eq_row x.1 g hg]
  · have := diag x
    simp only [LinearMap.comp_apply, hι, hQ, hQ']
    split_ifs at this ⊢ <;> exact this
  · simp only [LinearMap.comp_apply, hι, hQ, hQ'] at hne
    split_ifs at hne ⊢ <;> exact hne
  · refine (h.infinityDifferential_column_apply (Q (ι (single x 1))) g).trans ?_
    simp only [LinearMap.comp_apply, hι]
    rw [show ι (levelComponent lab lab {l} _ (single x 1)) = _ from
      mapDomain_levelComponent hlab x]
    exact DFunLike.congr_fun (LinearMap.congr_fun hQd (single x.1 1)) g
  · refine (h.infinityDifferential_row_apply (Q' (ι (single x 1))) g).trans ?_
    simp only [LinearMap.comp_apply, hι]
    rw [show ι (levelComponent lab lab {l} _ (single x 1)) = _ from
      mapDomain_levelComponent hlab x]
    exact DFunLike.congr_fun (LinearMap.congr_fun hQ'd (single x.1 1)) g

end HasSelectedCounts

end WindingFrame

end FloerAnalysis.Surgery
