/-
Finiteness and positivity for the counts of the winding triples.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.SquareZeroPath
import Canon.Lemmas.FloerAnalysis.SURG.WindingAdmissible
import Canon.Lemmas.FloerAnalysis.SURG.WindingData
import Canon.Lemmas.FloerAnalysis.SURG.WindingMaps
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.DiscPointsFinite
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedFinite

/-!
# The counted discs and triangles of the winding triples

Let the diagram of the surgery be admissible.  A class of discs of the lower circles and the
winding family, or of the winding family and the cores, has one multiplicity at both basepoints,
so with data in which both are marked the classes that the hat differentials count are bounded;
the selected triangles have given multiplicities at both.  Hence, at transversal paths and
families, the counted discs and triangles of both triples are finitely many.  Holomorphic discs
and triangles are nowhere negative at the basepoints.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.finite_knot_discs`, `nonneg_knot_discs`,
  `nonneg_triangles`, `finite_winding_discs`, `finite_column_triangles`,
  `finite_row_triangles`: the fields of `HasSelectedCounts` on finiteness and positivity.
-/

noncomputable section

open Set HeegaardFloer
open scoped Manifold ContDiff ENNReal

namespace FloerAnalysis.Surgery.WindingFrame

open FamilySpace (Family)

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ} (Δ : MultiAnalyticData (F.tripleW a b))
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d,
    TangentSpace 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) x →L[ℝ]
      TangentSpace 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) x}

include Δ in
/-- **The knot's diagram has finitely many discs of index one** at a path regular for the minus
complex: the field `finite_knot`. -/
theorem finite_knot_discs {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hreg : ((F.tripleW a b).pair 0 2 (by decide)).IsMinusRegular p Jac)
    {M : (F.tripleW a b).Generator 0 2 → ℤ}
    (hM : ∀ (x y : (F.tripleW a b).Generator 0 2)
      (φ : (F.tripleW a b).DiscClass x y) (μ n : ℤ),
      IsMaslovIndex (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 2) φ μ →
        IsClassMultiplicity (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 2)
          F.wPoint φ n →
          μ - 2 * n = M x - M y)
    (hnull : ∀ f : S → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet F.lower)
      (Manifold3.circleSet F.core) (range fun _ : Fin 1 => F.wPoint) f →
        ∀ q ∉ Manifold3.circleSet F.lower ∪ Manifold3.circleSet F.core, f q = 0) :
    ∀ x y : (F.tripleW a b).Generator 0 2, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ (F.tripleW a b).curve 0)
      (range ∘ (F.tripleW a b).curve 2) Jac x.1 y.1) := fun x y => by
  have : Subsingleton (Fin ((F.tripleW a b).pair 0 2 (by decide)).k) :=
    inferInstanceAs (Subsingleton (Fin 1))
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  exact (Δ.pairData 0 2 h02).finite_indexOneDiscs_of_isMinusRegular hp hp' hac hreg
    ⟨0, one_pos⟩ hM hnull x y

include Δ in
/-- **A disc of the knot's diagram is non-negative at `w`**: the field `nonneg_knot`. -/
theorem nonneg_knot_discs
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (x y : (F.tripleW a b).Generator 0 2)
    (φ : (F.tripleW a b).DiscClass (i := 0) (j := 2) x y)
    (h : Nonempty (unparametrizedModuli 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) Jac
      (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 2))
      x.1 y.1 φ)) (m : ℤ)
    (hm : IsClassMultiplicity (range ∘ (F.tripleW a b).curve 0)
      (range ∘ (F.tripleW a b).curve 2) F.wPoint φ m) : 0 ≤ m := by
  obtain ⟨⟨O, u, hu, rfl⟩⟩ := h
  obtain ⟨hV, -, hBV, -⟩ := Δ.data_conditions
  refine hasClassMultiplicity_nonneg
    (fun k => (isCompact_range (((F.tripleW a b).isCurveFamily_curve 0).continuous k)).isClosed)
    (fun k => (isCompact_range (((F.tripleW a b).isCurveFamily_curve 2).continuous k)).isClosed)
    (Δ.pairData 0 2 (by decide)).meetsEveryRegion hV hBV hac.2.1 hu ?_ hm
  exact fun h => (mem_iUnion.1 h).elim fun k hk => hk.elim
    ((F.tripleW a b).notMem_circle (F.points_notMem_familySet a b).1 0 k)
    ((F.tripleW a b).notMem_circle (F.points_notMem_familySet a b).1 2 k)

variable {T : ℝ} {J : Family (Fin (F.tripleW a b).d → ℂ)
    (SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d)}
  (hfam : IsTriangleFamily (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1)
    (range ∘ (F.tripleW a b).curve 2) Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J)

include hfam in
/-- **The triangles are non-negative at the basepoints**: the field `nonneg`. -/
theorem nonneg_triangles (x : (F.tripleW a b).Generator 0 1) (y : (F.tripleW a b).Generator 1 2)
    (v : (F.tripleW a b).Generator 0 2) (ψ : (F.tripleW a b).TriClass x y v)
    (h : Nonempty ↥(triangleModuli 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) J ψ)) (m : ℤ)
    (hm : IsTriangleMultiplicity (S := (F.tripleW a b).Surface) F.wPoint ψ m ∨
      IsTriangleMultiplicity (S := (F.tripleW a b).Surface) F.zPoint ψ m) : 0 ≤ m :=
  h.elim fun u => hm.elim
    (fun hm => (Δ.multiplicity_nonneg_of_triangle (i := 0) (j := 1) (l := 2) hfam u.2
      (F.points_notMem_familySet a b).1 hm).1)
    fun hm => (Δ.multiplicity_nonneg_of_triangle (i := 0) (j := 1) (l := 2) hfam u.2
      (F.points_notMem_familySet a b).2 hm).1

variable (hadm : ((F.tripleZ a b).pair 0 1 (by decide)).IsAdmissible)

include Δ hadm in
/-- The discs counted by the hat differential of a pair, with one multiplicity at both basepoints,
are finitely many in both triples. -/
theorem finite_discPoints_pair {i j : Fin 3} (hij : i ≠ j)
    {P : ℝ → ∀ x : SymmetricProductSpace (F.tripleW a b).Surface (F.tripleW a b).d,
      TangentSpace 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) x →L[ℝ]
        TangentSpace 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) x}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (hsame : ∀ (x y : (F.tripleW a b).Generator i j) (φ : (F.tripleW a b).DiscClass x y) (n : ℤ),
      IsClassMultiplicity (range ∘ (F.tripleW a b).curve i) (range ∘ (F.tripleW a b).curve j)
          F.wPoint φ n ↔
        IsClassMultiplicity (range ∘ (F.tripleW a b).curve i) (range ∘ (F.tripleW a b).curve j)
          F.zPoint φ n)
    (hfin : ∀ (x y : (F.tripleW a b).Generator i j) (φ : (F.tripleW a b).DiscClass x y),
      IsWFree (range ∘ (F.tripleW a b).curve i) (range ∘ (F.tripleW a b).curve j)
        (F.tripleW a b).w φ →
      IsMaslovIndex (range ∘ (F.tripleW a b).curve i) (range ∘ (F.tripleW a b).curve j) φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) P
        (torus (range ∘ (F.tripleW a b).curve i))
        (torus (range ∘ (F.tripleW a b).curve j)) x.1 y.1 φ).Finite) :
    (∀ x y : (F.tripleW a b).Generator i j, Finite ((F.tripleW a b).DiscPoints P x y)) ∧
      ∀ x y : (F.tripleZ a b).Generator i j, Finite ((F.tripleZ a b).DiscPoints P x y) := by
  have hW : ∀ x y : (F.tripleW a b).Generator i j,
      Finite ((F.tripleW a b).DiscPoints P x y) := fun x y => by
    obtain ⟨M, hM⟩ := Δ.exists_multiplicity_bound_disc_at
      (Q := ({F.wPoint, F.zPoint} : Set S))
      (by rintro _ (rfl | rfl); exacts [(F.points_notMem_familySet a b).1,
        (F.points_notMem_familySet a b).2])
      (fun φ hφ hφQ h0 => F.eq_zero_of_nonneg hadm hφ (hφQ _ (Or.inl rfl)) (hφQ _ (Or.inr rfl)) h0)
      hij x y fun _ => 0
    refine Δ.finite_discPoints hij hP x y ⟨M, fun φ hw => hM φ hw ?_⟩ (hfin x y)
    have h0 := (hw ⟨0, one_pos⟩ 0).2 rfl
    rintro _ (rfl | rfl)
    exacts [h0, (hsame x y φ 0).1 h0]
  refine ⟨hW, fun x y => ?_⟩
  have hfree : ∀ φ : (F.tripleW a b).DiscClass x y,
      IsWFree (range ∘ (F.tripleW a b).curve i) (range ∘ (F.tripleW a b).curve j)
          (F.tripleZ a b).w φ →
        IsWFree (range ∘ (F.tripleW a b).curve i) (range ∘ (F.tripleW a b).curve j)
          (F.tripleW a b).w φ := fun φ h m n => (hsame x y φ n).trans (h m n)
  have := hW x y
  refine Finite.of_injective (β := (F.tripleW a b).DiscPoints P x y)
    (fun t => ⟨⟨t.1.1, hfree _ t.1.2.1, t.1.2.2⟩, t.2⟩) ?_
  rintro ⟨⟨φ, h⟩, u⟩ ⟨⟨φ', h'⟩, u'⟩ he
  cases he
  rfl

include Δ hadm in
/-- **The counted discs are finitely many**: the field `finite_discs`, when the discs of the
winding family and the cores have one multiplicity at both basepoints and the classes of index one
that avoid the basepoint have finitely many discs each. -/
theorem finite_winding_discs
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hθ : ∀ (y y' : (F.tripleW a b).Generator 1 2)
      (φ : (F.tripleW a b).DiscClass (i := 1) (j := 2) y y') (m n : ℤ),
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.winding a b) (range ∘ F.core)
        F.wPoint φ m →
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ F.winding a b) (range ∘ F.core)
        F.zPoint φ n → n = m)
    (hfab : ∀ (x y : (F.tripleW a b).Generator 0 1) (φ : (F.tripleW a b).DiscClass x y),
      IsWFree (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1)
        (F.tripleW a b).w φ →
      IsMaslovIndex (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1) φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) Jab
        (torus (range ∘ (F.tripleW a b).curve 0)) (torus (range ∘ (F.tripleW a b).curve 1))
        x.1 y.1 φ).Finite)
    (hfbc : ∀ (x y : (F.tripleW a b).Generator 1 2) (φ : (F.tripleW a b).DiscClass x y),
      IsWFree (range ∘ (F.tripleW a b).curve 1) (range ∘ (F.tripleW a b).curve 2)
        (F.tripleW a b).w φ →
      IsMaslovIndex (range ∘ (F.tripleW a b).curve 1) (range ∘ (F.tripleW a b).curve 2) φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) Jbc
        (torus (range ∘ (F.tripleW a b).curve 1)) (torus (range ∘ (F.tripleW a b).curve 2))
        x.1 y.1 φ).Finite) :
    (∀ x x', Finite ((F.tripleW a b).DiscPoints Jab (i := 0) (j := 1) x x')) ∧
    (∀ x x', Finite ((F.tripleZ a b).DiscPoints Jab (i := 0) (j := 1) x x')) ∧
    (∀ y y', Finite ((F.tripleW a b).DiscPoints Jbc (i := 1) (j := 2) y y')) ∧
    ∀ y y', Finite ((F.tripleZ a b).DiscPoints Jbc (i := 1) (j := 2) y y') := by
  obtain ⟨h₁, h₂⟩ := finite_discPoints_pair Δ hadm (i := 0) (j := 1) (by decide) hab
    (fun _ _ φ n => F.hasClassMultiplicity_wPoint_iff a b φ n) hfab
  refine ⟨h₁, h₂, finite_discPoints_pair Δ hadm (i := 1) (j := 2) (by decide) hbc
    (fun y y' φ n => ?_) hfbc⟩
  obtain ⟨hoffw, hoffz⟩ := F.points_notMem_familySet a b
  obtain ⟨m, hm, -⟩ := existsUnique_multiplicity (F.tripleW a b) hoffw φ
  obtain ⟨m', hm', -⟩ := existsUnique_multiplicity (F.tripleW a b) hoffz φ
  constructor <;> intro h
  · obtain rfl := hθ y y' φ n m' h hm'
    exact hm'
  · obtain rfl := hθ y y' φ m n hm h
    exact hm

variable (A : (F.tripleW a b).Generator 0 2 → ℤ) (t : ℤ)
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)

include hfam hadm hab hbc hac in
/-- **The counted triangles of the column are finitely many** at transversal paths and families:
one half of the field `finite_triangles`. -/
theorem finite_column_triangles
    (hdab : (F.tripleW a b).HasPositiveDiscs 0 1 Jab)
    (hdbc : (F.tripleW a b).HasPositiveDiscs 1 2 Jbc)
    (hdac : (F.tripleW a b).HasPositiveDiscs 0 2 Jac)
    (hneg : ∀ x y v (k : (F.tripleW a b).TriClass (i := 0) (j := 1) (l := 2) x y v) (ν : ℤ),
      IsWFreeTriangle (F.tripleW a b).w k → ν < 0 →
      IsTriangleIndex (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1)
        (range ∘ (F.tripleW a b).curve 2) k ν →
          triangleModuli 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) J k = ∅)
    (hiso : ∀ x y v (k : (F.tripleW a b).TriClass (i := 0) (j := 1) (l := 2) x y v),
      IsWFreeTriangle (F.tripleW a b).w k →
      IsTriangleIndex (range ∘ (F.tripleW a b).curve 0) (range ∘ (F.tripleW a b).curve 1)
        (range ∘ (F.tripleW a b).curve 2) k 0 → F.columnSelection a b A t x y v k →
      DiscreteTopology (triangleModuli 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) J k)) :
    ∀ x y v, Finite ((F.tripleW a b).TrianglePoints (F.columnSelection a b A t) 0
      (fun _ _ _ ψ => ↥(triangleModuli 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) J ψ)) x y v) :=
    fun x y v => by
  obtain ⟨M, hM⟩ := F.exists_multiplicity_bound_triangle hadm Δ (i := 0) (j := 1) (l := 2)
    (by decide) (by decide) (by decide) x y v 0 (t - A v)
  exact Δ.finite_trianglePoints_triangleModuli (by decide) (by decide) (by decide) hab hbc hac
    hfam hdab hdbc hdac hneg le_rfl x y v (hiso x y v)
    ⟨M, fun ψ hψ hS => hM ψ hψ ((hψ ⟨0, one_pos⟩ 0).2 rfl) hS⟩

include hfam hadm hab hbc hac in
/-- **The counted triangles of the row are finitely many** at transversal paths and families:
the other half of the field `finite_triangles`. -/
theorem finite_row_triangles (hz : F.zPoint ∈ Δ.marked)
    (hdab : (F.tripleZ a b).HasPositiveDiscs 0 1 Jab)
    (hdbc : (F.tripleZ a b).HasPositiveDiscs 1 2 Jbc)
    (hdac : (F.tripleZ a b).HasPositiveDiscs 0 2 Jac)
    (hneg : ∀ x y v (k : (F.tripleZ a b).TriClass (i := 0) (j := 1) (l := 2) x y v) (ν : ℤ),
      IsWFreeTriangle (F.tripleZ a b).w k → ν < 0 →
      IsTriangleIndex (range ∘ (F.tripleZ a b).curve 0) (range ∘ (F.tripleZ a b).curve 1)
        (range ∘ (F.tripleZ a b).curve 2) k ν →
          triangleModuli 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) J k = ∅)
    (hiso : ∀ x y v (k : (F.tripleZ a b).TriClass (i := 0) (j := 1) (l := 2) x y v),
      IsWFreeTriangle (F.tripleZ a b).w k →
      IsTriangleIndex (range ∘ (F.tripleZ a b).curve 0) (range ∘ (F.tripleZ a b).curve 1)
        (range ∘ (F.tripleZ a b).curve 2) k 0 → F.rowSelection a b A t x y v k →
      DiscreteTopology (triangleModuli 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) J k)) :
    ∀ x y v, Finite ((F.tripleZ a b).TrianglePoints (F.rowSelection a b A t) 0
      (fun _ _ _ ψ => ↥(triangleModuli 𝓘(ℝ, Fin (F.tripleW a b).d → ℂ) J ψ)) x y v) :=
    fun x y v => by
  obtain ⟨M, hM⟩ := F.exists_multiplicity_bound_triangle hadm (F.zData Δ hz) (i := 0) (j := 1)
    (l := 2) (by decide) (by decide) (by decide) x y v (A v - t) 0
  exact (F.zData Δ hz).finite_trianglePoints_triangleModuli (by decide) (by decide) (by decide)
    hab hbc hac hfam hdab hdbc hdac hneg le_rfl x y v (hiso x y v)
    ⟨M, fun ψ hψ hS => hM ψ hψ hS ((hψ ⟨0, one_pos⟩ 0).2 rfl)⟩

end FloerAnalysis.Surgery.WindingFrame
