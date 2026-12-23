/-
Admissibility of the triple diagrams of a winding frame at both basepoints.
-/
import Canon.Lemmas.FloerAnalysis.SURG.TranslateDomains
import Canon.Lemmas.FloerAnalysis.TRI.FiniteDomains

/-!
# Admissibility of the winding triples at both basepoints

The winding family is a family beside the translates, so a multi-periodic domain of a winding
triple that vanishes at both basepoints is split along the lower circles and the winding family up
to chains in the bands of the translates.  If the diagram of the surgery is admissible and the
domain is nowhere negative, it vanishes.  Hence the triangle domains with given vertices and given
multiplicities at the two basepoints are bounded.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.eq_zero_of_nonneg`: admissibility at both basepoints.
* `FloerAnalysis.Surgery.WindingFrame.exists_periodicClass`: classes with given jumps across the
  translates.
* `FloerAnalysis.Surgery.WindingFrame.exists_multiplicity_bound_triangle`: the bound.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.Surgery

namespace WindingFrame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {a b : ℕ} {t : ℝ} {ht : |t| ≤ 1 / 4} {h0 : t ≠ 0}

/-- The winding family is a family beside the translates. -/
theorem isTranslateTriple : IsTranslateTriple (F.tripleAt a b ht h0) F (1 / 4, 0) where
  lower := rfl
  core := rfl
  translate _ hj s := (F.winding_exp a b hj s).trans (by rw [wave_quarter])
  small := by norm_num
  ne h := by norm_num [Prod.ext_iff] at h
  band_only j hj p u hp hu := by
    rcases F.winding_cases a b F.μ u with ⟨h, -⟩ | ⟨-, θ, hθ, -, hs⟩ | ⟨-, -, hs⟩
    · exact h rfl
    · exact hj (F.band_disjoint j F.μ p _ (hp.trans_lt (by norm_num)) (hθ.trans (by norm_num))
        (hu.symm.trans hs))
    · exact F.long_notMem_band j p u hj (hp.trans_lt (by norm_num)) (hs.symm.trans hu)
  segment _ hy := F.notMem_winding a b hy

/-- A point is on no circle of the triple when it is on none of the three families. -/
theorem notMem_curves_iff {x : S} :
    x ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S) ↔
      x ∉ circleSet F.lower ∧ x ∉ circleSet (F.winding a b) ∧ x ∉ circleSet F.core :=
  F.isTranslateTriple.notMem_curves_iff

/-- A multi-periodic domain that vanishes at both basepoints is, off all the circles, a function
split along the lower circles and the winding family plus chains in the narrow bands other than
that of the meridian. -/
theorem exists_isSplit_add_chainSum {φ : S → ℤ}
    (hφ : (F.tripleAt a b ht h0).IsMultiPeriodicDomain φ)
    (hw : φ F.wPoint = 0) (hz : φ F.zPoint = 0) :
    ∃ (c : Fin d → ℤ) (ψ : S → ℤ), c F.μ = 0 ∧
      IsSplit (circleSet F.lower) (circleSet (F.winding a b)) ψ ∧
      ∀ x, x ∉ circleSet F.lower → x ∉ circleSet (F.winding a b) → x ∉ circleSet F.core →
        φ x = ψ x + F.chainSum (1 / 4, 0) c x :=
  F.isTranslateTriple.exists_isSplit_add_chainSum hφ hw hz

/-- **Admissibility at both basepoints.**  If the diagram of the surgery is admissible, a
multi-periodic domain of a winding triple that vanishes at both basepoints and is nowhere
negative off the circles vanishes there. -/
theorem eq_zero_of_nonneg (hadm : ((F.tripleZ a b).pair 0 1 (by decide)).IsAdmissible)
    {φ : S → ℤ} (hφ : (F.tripleAt a b ht h0).IsMultiPeriodicDomain φ) (hw : φ F.wPoint = 0)
    (hz : φ F.zPoint = 0)
    (hpos : ∀ p ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S), 0 ≤ φ p) :
    ∀ p ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S), φ p = 0 :=
  F.isTranslateTriple.eq_zero_of_nonneg hadm hφ hw hz hpos

/-- **Periodic classes.**  At a common point of the winding family and the cores there are classes
of index zero, zero at `w`, with any jumps across the translates and none across the wound
longitude. -/
theorem exists_periodicClass {y : SymmetricProductSpace S d}
    (hy : y ∈ torus (range ∘ F.winding a b) ∩ torus (range ∘ F.core))
    {n : Fin d → ℤ} (hμ : n F.μ = 0) :
    ∃ (φ : WhitneyClass (torus (range ∘ F.winding a b)) (torus (range ∘ F.core)) y y)
      (g : S → ℤ), IsMaslovIndex (range ∘ F.winding a b) (range ∘ F.core) φ 0 ∧
      IsDomain (range ∘ F.winding a b) (range ∘ F.core) φ g ∧ g F.wPoint = 0 ∧
      ∀ k θ, (∀ j, F.winding a b k (Circle.exp θ) ∉ range (F.core j)) →
        HasJump g (F.winding a b k) θ (n k) := by
  obtain ⟨φ, g, hφ, hg, hw, -, hj⟩ := (F.isTranslateTriple (a := a) (b := b) (t := -(1 / 4))
    (ht := by norm_num) (h0 := by norm_num)).exists_periodicClass hy hμ
  exact ⟨φ, g, hφ, hg, hw, hj⟩

/-- **The bound.**  If the diagram of the surgery is admissible, the non-negative multiplicities
of the `w`-free classes of triangles of a winding triple that connect three generators and have
given multiplicities at the two basepoints are bounded at the marked points. -/
theorem exists_multiplicity_bound_triangle
    (hadm : ((F.tripleZ a b).pair 0 1 (by decide)).IsAdmissible)
    (Δ : MultiAnalyticData (F.tripleAt a b ht h0))
    {i j l : Fin 3} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (x : (F.tripleAt a b ht h0).Generator i j) (y : (F.tripleAt a b ht h0).Generator j l)
    (v : (F.tripleAt a b ht h0).Generator i l) (kw kz : ℤ) :
    ∃ M : ℕ, ∀ ψ : TriangleClass (torus (range ∘ (F.tripleAt a b ht h0).curve i))
        (torus (range ∘ (F.tripleAt a b ht h0).curve j))
        (torus (range ∘ (F.tripleAt a b ht h0).curve l)) x.1 y.1 v.1,
      IsWFreeTriangle (F.tripleAt a b ht h0).w ψ →
      IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) F.wPoint ψ kw →
      IsTriangleMultiplicity (S := (F.tripleAt a b ht h0).Surface) F.zPoint ψ kz →
      (∀ p ∈ Δ.marked, ∀ m, IsTriangleMultiplicity p ψ m → 0 ≤ m) →
      ∀ p ∈ Δ.marked, ∀ m, IsTriangleMultiplicity p ψ m → m ≤ (M : ℤ) := by
  classical
  have hne : F.zPoint ≠ F.wPoint := fun h => by
    obtain ⟨h2, -⟩ := (F.isBand F.μ).injective (F.s₀, 1 / 4) (F.s₀, -(1 / 4)) (by norm_num)
      (by norm_num) h
    norm_num at h2
  have hoff : ∀ q ∈ ({F.wPoint, F.zPoint} : Set S),
      q ∉ (⋃ i, ⋃ c, range ((F.tripleAt a b ht h0).curve i c) : Set S) := by
    rintro _ (rfl | rfl) <;> exact F.notMem_curves_iff.2
      ⟨F.notMem_lower (by norm_num), F.notMem_winding a b (by norm_num),
        F.notMem_core (by norm_num) (by norm_num)⟩
  obtain ⟨M, hM⟩ := Δ.exists_multiplicity_bound_triangle_at (Q := {F.wPoint, F.zPoint}) hoff
    (fun φ hφ hφQ h0 => F.eq_zero_of_nonneg hadm hφ (hφQ _ (Or.inl rfl)) (hφQ _ (Or.inr rfl)) h0)
    hij hjl hil x y v fun q => if q = F.wPoint then kw else kz
  refine ⟨M, fun ψ hψ hψw hψz => hM ψ hψ ?_⟩
  rintro _ (rfl | rfl)
  · convert hψw using 1
    exact if_pos rfl
  · convert hψz using 1
    exact if_neg hne


end WindingFrame

end FloerAnalysis.Surgery
