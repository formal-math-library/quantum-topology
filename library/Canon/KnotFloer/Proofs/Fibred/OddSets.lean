/-
Two disjoint closed sets of generators of odd size give rank two at one level.
-/
import Canon.Lemmas.FloerApplications.KnotFibred.TwoClasses
import Canon.Lemmas.FloerAnalysis.Grid.GradedSymmetry
import Canon.Lemmas.FurtherProofs.GenusLevel.Proofs.IsolatedLevel

/-!
# Odd sets of generators

On a diagram of a knot let two disjoint sets of generators have one level, and let each be closed
under the classes of index one with non-negative domains off both basepoints.  The differential of
the associated graded complex counts discs in such classes only, so each set of odd size carries
a class, and the knot has hat homology of rank at least two at the absolute level of the sets.

## Main results

* `FarFloer.FibredDetection.exists_level_of_oddSets`: the level with its properties.
-/

noncomputable section

open Set Module HeegaardFloer GridConcordance FloerAnalysis FloerAnalysis.Grid
open HeegaardFloer.ClassMaslov (cornerSign)
open Metric (sphere)
open scoped Manifold ContDiff

namespace FarFloer.FibredDetection

/-- A level has rank at most one when it has at most one class that is not zero, in one degree. -/
theorem levelRank_le_one_iff {C : GridConcordance.FilteredComplex} {a : ℤ} :
    levelRank C a ≤ 1 ↔
      (∀ e e', Nontrivial (GradedPieceHomology C.grading C.filtration C.d e a) →
        Nontrivial (GradedPieceHomology C.grading C.filtration C.d e' a) → e = e') ∧
      ∀ e (u v : GradedPieceHomology C.grading C.filtration C.d e a), u ≠ 0 → v ≠ 0 → u = v := by
  have htwo : ∀ k : ZMod 2, k ≠ 0 → k = 1 := by decide
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype C.Generator := Fintype.ofFinite _
  set r : ℤ → ℕ := fun e =>
    finrank (ZMod 2) (GradedPieceHomology C.grading C.filtration C.d e a) with hr
  have hfin : (Function.support r).Finite := finite_support_finrank_gradedPieceHomology C a
  have hpos : ∀ e, Nontrivial (GradedPieceHomology C.grading C.filtration C.d e a) → 0 < r e :=
    fun e _ => finrank_pos
  have hmem : ∀ e, Nontrivial (GradedPieceHomology C.grading C.filtration C.d e a) →
      e ∈ hfin.toFinset := fun e he => hfin.mem_toFinset.2 (hpos e he).ne'
  change ∑ᶠ e, r e ≤ 1 ↔ _
  refine ⟨fun h => ⟨fun e e' he he' => ?_, fun e u v hu hv => ?_⟩, fun ⟨hone, huniq⟩ => ?_⟩
  · rw [finsum_eq_sum _ hfin] at h
    by_contra hne
    have h2 := Finset.sum_le_sum_of_subset (f := r)
      (Finset.insert_subset (hmem e he) (Finset.singleton_subset_iff.2 (hmem e' he')))
    rw [Finset.sum_pair hne] at h2
    have := hpos e he
    have := hpos e' he'
    omega
  · rw [finsum_eq_sum _ hfin] at h
    have h1 := (Finset.single_le_sum (f := r) (fun _ _ => Nat.zero_le _)
      (hmem e (nontrivial_of_ne u 0 hu))).trans h
    obtain ⟨w, hw⟩ := finrank_le_one_iff.1 h1
    have hone : ∀ x : GradedPieceHomology C.grading C.filtration C.d e a, x ≠ 0 → x = w :=
      fun x hx => by
        obtain ⟨k, rfl⟩ := hw x
        rw [htwo k fun hk => hx (by rw [hk, zero_smul]), one_smul]
    rw [hone u hu, hone v hv]
  · by_cases h : ∃ e, Nontrivial (GradedPieceHomology C.grading C.filtration C.d e a)
    · obtain ⟨e, he⟩ := h
      rw [finsum_eq_single r e fun e' hne => by
        by_contra h0
        exact hne (hone e' e (nontrivial_of_finrank_pos (pos_iff_ne_zero.2 h0)) he)]
      obtain ⟨v, hv⟩ := exists_ne (0 : GradedPieceHomology C.grading C.filtration C.d e a)
      refine finrank_le_one v fun w => ?_
      by_cases hw : w = 0
      · exact ⟨0, by rw [hw, zero_smul]⟩
      · exact ⟨1, by rw [one_smul, huniq e v w hv hw]⟩
    · push Not at h
      rw [finsum_eq_zero_of_forall_eq_zero fun e => ?_]
      · exact Nat.zero_le _
      · have := h e
        exact finrank_zero_of_subsingleton

/-- A set of generators closed under the classes of index one with non-negative domains off both
kinds of basepoints. -/
def IsClosedSet (D : PointedDiagram) (z : Fin D.k → D.Surface) (X : Finset D.Generator) : Prop :=
  ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y) (f : D.Surface → ℤ),
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
    FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
    (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
    (∀ m, f (D.w m) = 0) → (∀ m, f (z m) = 0) → (x ∈ X ↔ y ∈ X)

/-- **The level of two odd sets.**  Two disjoint closed sets of generators of odd size at the level
zero of `-n` have an absolute level `c` at which every hat complex of the knot has rank at least
two.  The signed count of the generators by the powers `t ^ (c - n x)` is symmetric in `t` and not
zero at one. -/
theorem exists_level_of_oddSets
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (D : PointedDiagram)
    (hk : D.k = 1) (z : Fin D.k → D.Surface)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (A : AnalyticData D)
    [Fintype D.Generator] {σ τ : D.Generator → Fin D.d → Circle}
    {ρ : D.Generator → Equiv.Perm (Fin D.d)}
    (hσ : ∀ x, SymmetricProductSpace.mk (fun j => D.lower j (σ x j)) =
      (x : SymmetricProductSpace D.Surface D.d))
    (hρ : ∀ x, (fun j => D.upper j (τ x j)) = (fun j => D.lower j (σ x j)) ∘ ρ x)
    (n : D.Generator → ℤ) (hn : D.IsLevel (Set.finite_range z).toFinset fun x => -n x)
    {X Y : Finset D.Generator} (hX₀ : ∀ x ∈ X, n x = 0) (hY₀ : ∀ x ∈ Y, n x = 0)
    (hX : IsClosedSet D z X) (hY : IsClosedSet D z Y) (hXodd : Odd X.card) (hYodd : Odd Y.card)
    (hXY : Disjoint X Y) :
    ∃ c : ℤ,
      (∑ x, (cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ)) ≠ 0 ∧
      (∀ t : ℚ, t ≠ 0 →
        ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : ℚ) * t ^ (c - n x) =
          ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : ℚ) * t ^ (-(c - n x))) ∧
      ∀ C, IsHatKnotComplex K C → 1 < levelRank C c := by
  classical
  -- the complex of the diagram at a path is a hat complex of the knot
  obtain ⟨l, G₀, -, hG₀⟩ := _root_.Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨C₀, h₀⟩ := exists_isHatKnotComplex hG₀
  obtain ⟨m, rfl⟩ := hG₀.exists_add_two
  obtain ⟨hG, hcmp⟩ := exists_gridComparison hG₀
    (fun D x y φ => existsUnique_isMaslovIndex_and_index_formula_proved D x y φ)
    (fun D A h => counts_in_nice_diagrams_polygonDomain D A h)
    (fun D z hD hA data D' hk' z' hD' hA' data' =>
      hatComplex_equivalent_tensor_vPower_proved K D z hD hA data D' hk' z' hD' hA' data')
  obtain ⟨J, hJ, C, ⟨e, hM, hL, hd⟩, hC⟩ := exists_of_holdsForGenericPath A.toNearlySymmetricData
    (A.toNearlySymmetricData.holdsForGenericPath_isPath_and
      (holdsForGenericPath_exists_isHatKnotComplex hG hcmp
        areEquivalentForGenericPaths_of_offCurves h₀ D hk z hK A.toNearlySymmetricData
        A.disjoint_closure))
  have : Subsingleton (Fin D.k) := hk ▸ inferInstanceAs (Subsingleton (Fin 1))
  have hj := BP.classesJoin_of_isKnotDiagramOf K hK
  obtain ⟨x₁, hx₁⟩ : X.Nonempty := Finset.card_pos.1 hXodd.pos
  have hdiff : ∀ x, C.level (e.symm x) = C.level (e.symm x₁) - n x := fun x => by
    obtain ⟨φ, m₀, m, -, hm₀, hm, -⟩ := hj x₁ x
    have h : C.level (e.symm x₁) - C.level (e.symm x) = -n x₁ - -n x :=
      (hL x₁ x φ m₀ m hm₀ hm).trans (hn x₁ x φ m₀ m hm₀ hm).symm
    linarith [hX₀ x₁ hx₁]
  obtain ⟨hne, hsymm⟩ := FurtherProofs.GenusLevel.signedCount_of_level hC hj e hM x₁ hσ hρ hdiff
  refine ⟨C.level (e.symm x₁), hne, hsymm, fun C' hC' => ?_⟩
  rw [← levelRank_eq_of_equivalent (hC.equivalent hC'), ← not_le]
  intro hle
  obtain ⟨hone, huniq⟩ := levelRank_le_one_iff.1 hle
  -- a closed set is carried to a set of one level closed in the complex
  have hcarry : ∀ Z : Finset D.Generator, (∀ x ∈ Z, n x = 0) → IsClosedSet D z Z →
      let Z' := Z.map e.symm.toEmbedding
      (∀ x ∈ Z', C.level x = C.level (e.symm x₁)) ∧
        (∀ x ∈ Z', ∀ y, C.d (Finsupp.single x 1) y ≠ 0 → C.level y = C.level (e.symm x₁) →
          y ∈ Z') ∧
        ∀ y ∈ Z', ∀ x, C.d (Finsupp.single x 1) y ≠ 0 → C.level x = C.level (e.symm x₁) →
          x ∈ Z' := by
    intro Z hZ₀ hZ Z'
    have hmem : ∀ x, x ∈ Z' ↔ e x ∈ Z := fun x => by simp [Z', Finset.mem_map_equiv]
    have hlev : ∀ x ∈ Z', C.level x = C.level (e.symm x₁) := fun x hx => by
      simpa [hZ₀ _ ((hmem x).1 hx)] using hdiff (e x)
    have hiff : ∀ x y, C.d (Finsupp.single x 1) y ≠ 0 → C.level x = C.level y →
        (x ∈ Z' ↔ y ∈ Z') := fun x y hxy heq => by
      obtain ⟨φ, f, h1, h2, h3, h4, h5⟩ := exists_domain_of_entry_of_level_eq ⟨0, by omega⟩
        (vanishesOnPeriodic_of_isKnotDiagramOf_sphere hk hK) A.toNearlySymmetricData hJ hL
        (x := e x) (y := e y) (by rwa [← hd]) (by simpa using heq)
      rw [hmem, hmem]
      exact hZ _ _ φ f h1 h2 h3 h4 h5
    exact ⟨hlev, fun x hx y hxy hy => (hiff x y hxy ((hlev x hx).trans hy.symm)).1 hx,
      fun y hy x hxy hx => (hiff x y hxy (hx.trans (hlev y hy).symm)).2 hy⟩
  obtain ⟨hXl, hXo, hXi⟩ := hcarry X hX₀ hX
  obtain ⟨hYl, hYo, hYi⟩ := hcarry Y hY₀ hY
  exact not_disjoint_of_odd_card C _ _ hXl hYl hXo hXi hYo hYi (by simpa using hXodd)
    (by simpa using hYodd) hone huniq ((Finset.disjoint_map _).2 hXY)

end FarFloer.FibredDetection

end
