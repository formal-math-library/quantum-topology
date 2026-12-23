/-
The ends of the selected triangles of a winding triple and structures common to both triples.
-/
import Canon.Lemmas.FloerAnalysis.HS.GenericChoice
import Canon.Lemmas.FloerAnalysis.SURG.WindingMaps

/-!
# The ends of the selected triangles and common structures

For a selection that is invariant under splicing, a broken configuration that splices to a
selected class has a selected triangle.  So the parity of the ends of every class gives that of
the ends of the selected classes.  The triples of a winding frame with the two basepoints have the
same circles, so for data that differ in the basepoint alone they have the same paths and the same
families over the triangle, and one choice serves countably many generic conditions of both.

## Main results

* `FloerAnalysis.MultiDiagram.natCard_breakingClass_of_selected`: the fibre over a selected class.
* `FloerAnalysis.Surgery.WindingFrame.even_column_of_ends`, `even_row_of_ends`: the parity of the
  ends of the selected classes.
* `FloerAnalysis.Surgery.WindingFrame.exists_structures`: the common paths and family.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open HeegaardFloer Set

namespace FloerAnalysis

namespace MultiDiagram

variable {n : ℕ} (D : MultiDiagram n) {i j l : Fin n}
  {Jij Jjl Jil : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {S : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Prop} {μ : ℤ}
  {M : ∀ x y v, D.TriClass (i := i) (j := j) (l := l) x y v → Type}

/-- Over a selected class the broken configurations of the selected triangles are those of all
triangles. -/
theorem natCard_breakingClass_of_selected (hS : D.IsSpliceInvariant S) {x : D.Generator i j}
    {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v} (hk : S x y v k) :
    Nat.card {u // D.breakingClass Jij Jjl Jil S μ M (x := x) (y := y) (v := v) u = k} =
      Nat.card {u // D.breakingClass Jij Jjl Jil (fun _ _ _ _ => True) μ M
        (x := x) (y := y) (v := v) u = k} :=
  Nat.card_congr
    { toFun := fun u => match u with
        | ⟨.inl (.inl ⟨x', d, ⟨⟨ψ, h₁, h₂, _⟩, p⟩⟩), h⟩ =>
          ⟨.inl (.inl ⟨x', d, ⟨⟨ψ, h₁, h₂, trivial⟩, p⟩⟩), h⟩
        | ⟨.inl (.inr ⟨y', d, ⟨⟨ψ, h₁, h₂, _⟩, p⟩⟩), h⟩ =>
          ⟨.inl (.inr ⟨y', d, ⟨⟨ψ, h₁, h₂, trivial⟩, p⟩⟩), h⟩
        | ⟨.inr ⟨v', ⟨⟨ψ, h₁, h₂, _⟩, p⟩, d⟩, h⟩ =>
          ⟨.inr ⟨v', ⟨⟨ψ, h₁, h₂, trivial⟩, p⟩, d⟩, h⟩
      invFun := fun u => match u with
        | ⟨.inl (.inl ⟨x', d, ⟨⟨ψ, h₁, h₂, _⟩, p⟩⟩), h⟩ =>
          ⟨.inl (.inl ⟨x', d, ⟨⟨ψ, h₁, h₂,
            (hS.first x x' y v d.1.1 ψ d.1.2.1).1 ((congrArg (S _ _ _) h).mpr hk)⟩, p⟩⟩), h⟩
        | ⟨.inl (.inr ⟨y', d, ⟨⟨ψ, h₁, h₂, _⟩, p⟩⟩), h⟩ =>
          ⟨.inl (.inr ⟨y', d, ⟨⟨ψ, h₁, h₂,
            (hS.second x y y' v d.1.1 ψ d.1.2.1).1 ((congrArg (S _ _ _) h).mpr hk)⟩, p⟩⟩), h⟩
        | ⟨.inr ⟨v', ⟨⟨ψ, h₁, h₂, _⟩, p⟩, d⟩, h⟩ =>
          ⟨.inr ⟨v', ⟨⟨ψ, h₁, h₂,
            (hS.third x y v' v ψ d.1.1 d.1.2.1).1 ((congrArg (S _ _ _) h).mpr hk)⟩, p⟩, d⟩, h⟩
      left_inv := by
        rintro ⟨(⟨x', d, ⟨⟨ψ, h₁, h₂, h₃⟩, p⟩⟩ | ⟨y', d, ⟨⟨ψ, h₁, h₂, h₃⟩, p⟩⟩) |
          ⟨v', ⟨⟨ψ, h₁, h₂, h₃⟩, p⟩, d⟩, h⟩ <;> rfl
      right_inv := by
        rintro ⟨(⟨x', d, ⟨⟨ψ, h₁, h₂, h₃⟩, p⟩⟩ | ⟨y', d, ⟨⟨ψ, h₁, h₂, h₃⟩, p⟩⟩) |
          ⟨v', ⟨⟨ψ, h₁, h₂, h₃⟩, p⟩, d⟩, h⟩ <;> rfl }

end MultiDiagram

/-- Generic paths for data depend on the points, the open set and the metric alone. -/
theorem holdsForGenericPath_congr {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {B B' : Set S}
    {V V' : Set (SymmetricProductSpace S d)}
    {g g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : ∃ J, IsNearlySymmetric a b B V g J) (h' : ∃ J, IsNearlySymmetric a b B' V' g' J)
    (hB : B' = B) (hV : V' = V) (hg : g' = g)
    {P : (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hP : HoldsForGenericPath h' P) : HoldsForGenericPath h P := by
  subst hB hV hg
  exact hP

namespace Surgery.WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ} {A : (F.tripleW a b).Generator 0 2 → ℤ} {t : ℤ}

section Ends

variable
  (hlevel : ∀ x y (φ : (F.tripleW a b).DiscClass (i := 0) (j := 2) x y) (m n : ℤ),
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) F.wPoint
      φ m →
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.lower) (range ∘ F.core) F.zPoint
      φ n → n - m = A x - A y)
  (hlevelTheta : ∀ y y' (φ : (F.tripleW a b).DiscClass (i := 1) (j := 2) y y') (m n : ℤ),
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.winding a b) (range ∘ F.core)
      F.wPoint φ m →
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.winding a b) (range ∘ F.core)
      F.zPoint φ n → n = m)

include hlevel hlevelTheta

/-- The selection of the column is invariant under splicing. -/
theorem isSpliceInvariant_columnSelection :
    (F.tripleW a b).IsSpliceInvariant (F.columnSelection a b A t) := by
  obtain ⟨-, hz⟩ := F.points_notMem_familySet a b
  refine isSpliceInvariant_pointSelection hz (fun x x' φ hφ => ?_) (fun y y' φ hφ => ?_)
    fun v' v φ hφ => ?_
  · exact (F.hasClassMultiplicity_wPoint_iff a b φ 0).1 ((hφ ⟨0, one_pos⟩ 0).2 rfl)
  · obtain ⟨n, hn, -⟩ := existsUnique_multiplicity (F.tripleW a b) hz φ
    exact hlevelTheta y y' φ 0 n ((hφ ⟨0, one_pos⟩ 0).2 rfl) hn ▸ hn
  · obtain ⟨n, hn, -⟩ := existsUnique_multiplicity (F.tripleW a b) hz φ
    have := hlevel v' v φ 0 n ((hφ ⟨0, one_pos⟩ 0).2 rfl) hn
    exact (show n = t - A v - (t - A v') by omega) ▸ hn

/-- The selection of the row is invariant under splicing. -/
theorem isSpliceInvariant_rowSelection :
    (F.tripleZ a b).IsSpliceInvariant (F.rowSelection a b A t) := by
  obtain ⟨hw, -⟩ := F.points_notMem_familySet a b
  refine isSpliceInvariant_pointSelection hw (fun x x' φ hφ => ?_) (fun y y' φ hφ => ?_)
    fun v' v φ hφ => ?_
  · exact (F.hasClassMultiplicity_wPoint_iff a b φ 0).2 ((hφ ⟨0, one_pos⟩ 0).2 rfl)
  · obtain ⟨n, hn, -⟩ := existsUnique_multiplicity (F.tripleW a b) hw φ
    exact (hlevelTheta y y' φ n 0 hn ((hφ ⟨0, one_pos⟩ 0).2 rfl)).symm ▸ hn
  · obtain ⟨n, hn, -⟩ := existsUnique_multiplicity (F.tripleW a b) hw φ
    have := hlevel v' v φ n 0 hn ((hφ ⟨0, one_pos⟩ 0).2 rfl)
    exact (show n = A v - t - (A v' - t) by omega) ▸ hn

variable {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {M : ∀ x y v, (F.tripleW a b).TriClass (i := 0) (j := 1) (l := 2) x y v → Type}

/-- When the ends of all classes are even, so are those of the selected classes of the column. -/
theorem even_column_of_ends
    (hends : ∀ x y v (k : (F.tripleW a b).TriClass (i := 0) (j := 1) (l := 2) x y v),
      IsWFreeTriangle (F.tripleW a b).w k →
      IsTriangleIndex (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1)
        (range ∘ (F.tripleW a b).curve 2) k 1 →
      (Nat.card {u // (F.tripleW a b).breakingClass Jab Jbc Jac (fun _ _ _ _ => True) 0 M
        u = k} : ZMod 2) = 0)
    (x y v) (k : (F.tripleW a b).TriClass (i := 0) (j := 1) (l := 2) x y v)
    (hkw : IsWFreeTriangle (F.tripleW a b).w k)
    (hki : IsTriangleIndex (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1)
      (range ∘ (F.tripleW a b).curve 2) k 1)
    (hk : F.columnSelection a b A t x y v k) :
    (Nat.card {u // (F.tripleW a b).breakingClass Jab Jbc Jac (F.columnSelection a b A t) 0 M
      u = k} : ZMod 2) = 0 :=
  (congrArg Nat.cast ((F.tripleW a b).natCard_breakingClass_of_selected
    (isSpliceInvariant_columnSelection hlevel hlevelTheta) hk)).trans (hends x y v k hkw hki)

/-- When the ends of all classes are even, so are those of the selected classes of the row. -/
theorem even_row_of_ends
    (hends : ∀ x y v (k : (F.tripleZ a b).TriClass (i := 0) (j := 1) (l := 2) x y v),
      IsWFreeTriangle (F.tripleZ a b).w k →
      IsTriangleIndex (range ∘ (F.tripleZ a b).curve 0) (range ∘ (F.tripleZ a b).curve 1)
        (range ∘ (F.tripleZ a b).curve 2) k 1 →
      (Nat.card {u // (F.tripleZ a b).breakingClass Jab Jbc Jac (fun _ _ _ _ => True) 0 M
        u = k} : ZMod 2) = 0)
    (x y v) (k : (F.tripleZ a b).TriClass (i := 0) (j := 1) (l := 2) x y v)
    (hkw : IsWFreeTriangle (F.tripleZ a b).w k)
    (hki : IsTriangleIndex (range ∘ (F.tripleZ a b).curve 0) (range ∘ (F.tripleZ a b).curve 1)
      (range ∘ (F.tripleZ a b).curve 2) k 1)
    (hk : F.rowSelection a b A t x y v k) :
    (Nat.card {u // (F.tripleZ a b).breakingClass Jab Jbc Jac (F.rowSelection a b A t) 0 M
      u = k} : ZMod 2) = 0 :=
  (congrArg Nat.cast ((F.tripleZ a b).natCard_breakingClass_of_selected
    (isSpliceInvariant_rowSelection hlevel hlevelTheta) hk)).trans (hends x y v k hkw hki)

end Ends

section Structures

variable {ΔW : MultiAnalyticData (F.tripleW a b)} {ΔZ : MultiAnalyticData (F.tripleZ a b)}
  (hmarked : ΔZ.marked = ΔW.marked) (hnear : ΔZ.nearDiagonal = ΔW.nearDiagonal)
  (hmetric : ΔZ.metric = ΔW.metric)

include hmarked hnear hmetric

/-- **Structures for both triples.**  For countably many conditions on the paths of the pairs
that hold generically, for either basepoint, there are paths as near to the complex structure as
desired that satisfy all of them, and one family over the triangle that satisfies countably many
conditions that hold for generic families given such paths, for either basepoint. -/
theorem exists_structures {ι ι' κ κ' : Type*} [Countable ι] [Countable ι'] [Countable κ]
    [Countable κ']
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hO : O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)))
    (PW : ι → ∀ i j : Fin 3, i < j → (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop)
    (hPW : ∀ c i j (h : i < j), (ΔW.pairData i j h.ne).HoldsForGenericPath (PW c i j h))
    (PZ : ι' → ∀ i j : Fin 3, i < j → (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop)
    (hPZ : ∀ c i j (h : i < j), (ΔZ.pairData i j h.ne).HoldsForGenericPath (PZ c i j h))
    (RW : κ → (Fin 3 → Fin 3 → ℝ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) →
      (ℂ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop)
    (hRW : ∀ c J, (∀ i j (h : i < j), (ΔW.pairData i j h.ne).IsPath (J i j) ∧
        (∀ e, PW e i j h (J i j)) ∧ ∀ e, PZ e i j h (J i j)) →
      HoldsForGenericTriangleFamily (range ∘ (F.tripleW a b).curve 0)
        (range ∘ (F.tripleW a b).curve 1) (range ∘ (F.tripleW a b).curve 2) ΔW.marked
        ΔW.nearDiagonal ΔW.metric (J 0 1) (J 1 2) (J 0 2) (RW c J))
    (RZ : κ' → (Fin 3 → Fin 3 → ℝ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) →
      (ℂ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop)
    (hRZ : ∀ c J, (∀ i j (h : i < j), (ΔZ.pairData i j h.ne).IsPath (J i j) ∧
        (∀ e, PW e i j h (J i j)) ∧ ∀ e, PZ e i j h (J i j)) →
      HoldsForGenericTriangleFamily (range ∘ (F.tripleZ a b).curve 0)
        (range ∘ (F.tripleZ a b).curve 1) (range ∘ (F.tripleZ a b).curve 2) ΔZ.marked
        ΔZ.nearDiagonal ΔZ.metric (J 0 1) (J 1 2) (J 0 2) (RZ c J)) :
    ∃ (J : Fin 3 → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))
      (K : ℂ → ∀ x : SymmetricProductSpace S d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
      (∀ i j (h : i < j), J i j ∈ O ∧ (ΔW.pairData i j h.ne).IsPath (J i j) ∧
        (ΔZ.pairData i j h.ne).IsPath (J i j) ∧
        (∀ c, PW c i j h (J i j)) ∧ ∀ c, PZ c i j h (J i j)) ∧
      (∀ c, RW c J K) ∧ ∀ c, RZ c J K := by
  obtain ⟨J, hJ⟩ := HS.exists_paths ΔW hO (Sum.elim PW PZ) fun c i j h => by
    rcases c with c | c
    · exact hPW c i j h
    · exact holdsForGenericPath_congr _ _ hmarked hnear hmetric (hPZ c i j h)
  have hpath : ∀ i j (h : i < j), (ΔZ.pairData i j h.ne).IsPath (J i j) := fun i j h => by
    convert (hJ i j h).2.1 using 0
    simp only [MultiAnalyticData.pairData, hnear, hmetric]
    rfl
  have hfam : ∀ e : κ ⊕ κ', HoldsForGenericTriangleFamily (range ∘ (F.tripleW a b).curve 0)
      (range ∘ (F.tripleW a b).curve 1) (range ∘ (F.tripleW a b).curve 2) ΔW.marked
      ΔW.nearDiagonal ΔW.metric (J 0 1) (J 1 2) (J 0 2)
      (Sum.elim (fun c => RW c J) (fun c => RZ c J) e) := by
    rintro (c | c)
    · exact hRW c J fun i j h =>
        ⟨(hJ i j h).2.1, fun e => (hJ i j h).2.2 (.inl e), fun e => (hJ i j h).2.2 (.inr e)⟩
    · rw [← hmarked, ← hnear, ← hmetric]
      exact hRZ c J fun i j h =>
        ⟨hpath i j h, fun e => (hJ i j h).2.2 (.inl e), fun e => (hJ i j h).2.2 (.inr e)⟩
  obtain ⟨K, hK⟩ := HS.exists_families ΔW (fun i j h => (hJ i j h).2.1)
    (fun e i j l K => i = 0 → j = 1 → l = 2 → Sum.elim (fun c => RW c J) (fun c => RZ c J) e K)
    fun e i j l hij hjl => by
      obtain ⟨rfl, rfl, rfl⟩ : i = 0 ∧ j = 1 ∧ l = 2 := by omega
      simp only [forall_const]
      exact hfam e
  exact ⟨J, K 0 1 2, fun i j h => ⟨(hJ i j h).1, (hJ i j h).2.1, hpath i j h,
    fun c => (hJ i j h).2.2 (.inl c), fun c => (hJ i j h).2.2 (.inr c)⟩,
    fun c => hK (.inl c) 0 1 2 (by decide) (by decide) rfl rfl rfl,
    fun c => hK (.inr c) 0 1 2 (by decide) (by decide) rfl rfl rfl⟩

end Structures

end Surgery.WindingFrame

end FloerAnalysis
