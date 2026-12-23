/-
Two disjoint closed sets of generators at the top level of a diagram are not both odd when the top
group has rank one modulo two.
-/
import Canon.Lemmas.FloerApplications.KnotFibred.TwoClasses
import Canon.Lemmas.KnotFloer.GenusDetection.Proofs.IsolatedStateBound

/-!
# Disjoint closed sets at the top level

On a diagram of a knot let two sets of generators lie at the level that the symmetry of the signed
count forces to be at least the genus, each closed under the classes of index one with
non-negative domains off both basepoints.  The hat complex at a path has a class from each set of
odd size at that level, which is then the genus.  So if grid homology modulo two at the genus has
at most one class that is not zero, two disjoint sets are not both odd.

## Main results

* `FloerAnalysis.Grid.exists_isHatKnotComplex_at_path`
* `FloerAnalysis.Grid.not_disjoint_of_top_subsingleton`
-/

open Set HeegaardFloer GridConcordance
open HeegaardFloer.ClassMaslov (cornerSign)
open _root_.Grid (Diagram)
open Metric (sphere)
open scoped Manifold ContDiff DirectSum

noncomputable section

namespace FloerAnalysis.Grid

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A hat complex of the knot is the complex of a diagram of it at some path. -/
theorem exists_isHatKnotComplex_at_path (D : PointedDiagram) (hk : D.k = 1)
    (z : Fin D.k → D.Surface) (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K)
    (A : AnalyticData D) :
    ∃ (J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
        TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)
      (C : GridConcordance.FilteredComplex) (e : C.Generator ≃ D.Generator),
      A.toNearlySymmetricData.IsPath J ∧ IsHatKnotComplex K C ∧
        (∀ x y m, D.HasDegreeDifference (e x) (e y) m → C.maslov x - C.maslov y = m) ∧
        D.IsLevel (Set.finite_range z).toFinset (C.level ∘ e.symm) ∧
        ∀ x y, C.d (Finsupp.single x 1) y =
          D.hatDifferential J (Finsupp.single (e x) 1) (e y) := by
  obtain ⟨n, G₀, -, hG₀⟩ := _root_.Grid.Diagram.exists_presents_of_smooth le_rfl K
  obtain ⟨C₀, h₀⟩ := exists_isHatKnotComplex hG₀
  obtain ⟨m, rfl⟩ := hG₀.exists_add_two
  obtain ⟨hG, hcmp⟩ := exists_gridComparison hG₀
    (fun D x y φ => existsUnique_isMaslovIndex_and_index_formula_proved D x y φ)
    (fun D A h => counts_in_nice_diagrams_polygonDomain D A h)
    (fun D z hD hA data D' hk' z' hD' hA' data' =>
      hatComplex_equivalent_tensor_vPower_proved K D z hD hA data D' hk' z' hD' hA' data')
  obtain ⟨J, hJ, C, ⟨e, hM, hL, hd⟩, hCK⟩ := exists_of_holdsForGenericPath A.toNearlySymmetricData
    (A.toNearlySymmetricData.holdsForGenericPath_isPath_and
      (holdsForGenericPath_exists_isHatKnotComplex hG hcmp
        areEquivalentForGenericPaths_of_offCurves h₀ D hk z hK A.toNearlySymmetricData
        A.disjoint_closure))
  exact ⟨J, C, e, hJ, hCK, hM, hL, hd⟩

/-- The associated graded homology of a hat complex of a knot is hat grid homology. -/
theorem nonempty_gradedPieceHomology_equiv_gridHomology {C : GridConcordance.FilteredComplex}
    (hC : IsHatKnotComplex K C) {n : ℕ} {G : Diagram n} (hG : G.Presents K) (i : Fin n)
    (e a : ℤ) :
    Nonempty (GradedPieceHomology C.grading C.filtration C.d e a ≃ₗ[ZMod 2]
      G.gridHomology (ZMod 2) (fun _ => 1) {i} e fun _ => (a : ℚ)) := by
  obtain ⟨φ⟩ := nonempty_hatPieceHomology_equiv_gridHomology i hG.comp_eq e a
  obtain ⟨ψ⟩ := nonempty_gradedPieceHomology_equiv_of_homotopyEquivalent
    (gA := hatGrading G i) (lA := hatFiltration G i) (dA := GridConcordance.hatDifferential G i)
    (fun j x hx => differential_mem_hatGrading G i hx) (d_mem_grading C) (hC.2 n G hG i) e a
  exact ⟨ψ.symm.trans φ⟩

/-- **Two disjoint closed sets at the top level are not both odd** when hat grid homology modulo
two at the genus has at most one class that is not zero. -/
theorem not_disjoint_of_top_subsingleton (D : PointedDiagram) (hk : D.k = 1)
    (z : Fin D.k → D.Surface)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (A : AnalyticData D)
    [Fintype D.Generator] {σ τ : D.Generator → Fin D.d → Circle}
    {ρ : D.Generator → Equiv.Perm (Fin D.d)}
    (hσ : ∀ x, SymmetricProductSpace.mk (fun j => D.lower j (σ x j)) =
      (x : SymmetricProductSpace D.Surface D.d))
    (hρ : ∀ x, (fun j => D.upper j (τ x j)) = (fun j => D.lower j (σ x j)) ∘ ρ x)
    (n : D.Generator → ℤ) (hn : D.IsLevel (Set.finite_range z).toFinset fun x => -n x)
    (hbound : ∀ c : ℤ,
      IsUnit (∑ x, (cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ)) →
      (∀ t : ℚ, t ≠ 0 →
        ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : ℚ) * t ^ (c - n x) =
          ∑ x, ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : ℚ) * t ^ (-(c - n x))) →
      (Knot.genus K : ℤ) ≤ c)
    (X Y : Finset D.Generator) (hX₀ : ∀ x ∈ X, n x = 0) (hY₀ : ∀ x ∈ Y, n x = 0)
    (hX : ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y)
      (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
      (∀ m, f (D.w m) = 0) → (∀ m, f (z m) = 0) → (x ∈ X ↔ y ∈ X))
    (hY : ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y)
      (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
      (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
      (∀ m, f (D.w m) = 0) → (∀ m, f (z m) = 0) → (x ∈ Y ↔ y ∈ Y))
    (hXodd : Odd X.card) (hYodd : Odd Y.card)
    {l : ℕ} (G : Diagram l) (hG : G.Presents K) (i : Fin l)
    (hone : ∀ e e', Nontrivial (G.gridHomology (ZMod 2) (fun _ => 1) {i} e
        fun _ => ((Knot.genus K : ℤ) : ℚ)) →
      Nontrivial (G.gridHomology (ZMod 2) (fun _ => 1) {i} e'
        fun _ => ((Knot.genus K : ℤ) : ℚ)) → e = e')
    (huniq : ∀ e (u v : G.gridHomology (ZMod 2) (fun _ => 1) {i} e
      fun _ => ((Knot.genus K : ℤ) : ℚ)), u ≠ 0 → v ≠ 0 → u = v) :
    ¬ Disjoint X Y := by
  classical
  obtain ⟨J, C, e, hJ, hC, hM, hL, hd⟩ := exists_isHatKnotComplex_at_path D hk z hK A
  have := Fintype.ofFinite C.Generator
  have : Subsingleton (Fin D.k) := hk ▸ inferInstanceAs (Subsingleton (Fin 1))
  have i₀ : Fin D.k := ⟨0, by omega⟩
  have hz := vanishesOnPeriodic_of_isKnotDiagramOf_sphere hk hK
  have hj := BP.classesJoin_of_isKnotDiagramOf K hK
  obtain ⟨x₁, hx₁⟩ : X.Nonempty := Finset.card_pos.1 hXodd.pos
  set c := C.level (e.symm x₁)
  have hdiff : ∀ x, C.level (e.symm x) = c - n x := fun x => by
    obtain ⟨φ, m₀, m, -, hm₀, hm, -⟩ := hj x₁ x
    have h : c - C.level (e.symm x) = -n x₁ - -n x :=
      (hL x₁ x φ m₀ m hm₀ hm).trans (hn x₁ x φ m₀ m hm₀ hm).symm
    linarith [hX₀ x₁ hx₁]
  obtain ⟨ε, hε⟩ := exists_negOnePow_maslov_eq_cornerSign hj e hM
  have hsign : ∀ x, ((C.maslov (e.symm x)).negOnePow : ℚ) =
      ((ε : ℤ) : ℚ) * ((cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) : ℚ) := fun x => by
    rw [hε x _ _ _ (hσ x) (hρ x)]
    simp
  have hgenus : (Knot.genus K : ℤ) ≤ c := by
    refine hbound c (sum_cornerSign_mul_level_eq hC hj e hM hσ hρ x₁ n fun x => ?_).1 fun t ht => ?_
    · rw [hdiff x]
      ring
    · have h := sum_negOnePow_mul_zpow_level hC ht
      rw [← e.symm.sum_comp, ← e.symm.sum_comp] at h
      simp only [hsign, hdiff, mul_assoc, ← Finset.mul_sum] at h
      exact mul_left_cancel₀ (by exact_mod_cast ε.ne_zero) h
  -- a set is carried to a set of level `c` closed in the complex
  have hcarry : ∀ Z : Finset D.Generator, (∀ x ∈ Z, n x = 0) →
      (∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d) y)
        (f : D.Surface → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f →
        (∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p) →
        (∀ m, f (D.w m) = 0) → (∀ m, f (z m) = 0) → (x ∈ Z ↔ y ∈ Z)) →
      let Z' := Z.map e.symm.toEmbedding
      (∀ x ∈ Z', C.level x = c) ∧
        (∀ x ∈ Z', ∀ y, C.d (Finsupp.single x 1) y ≠ 0 → C.level y = c → y ∈ Z') ∧
        ∀ y ∈ Z', ∀ x, C.d (Finsupp.single x 1) y ≠ 0 → C.level x = c → x ∈ Z' := by
    intro Z hZ₀ hZ Z'
    have hmem : ∀ x, x ∈ Z' ↔ e x ∈ Z := fun x => by simp [Z', Finset.mem_map_equiv]
    have hlev : ∀ x ∈ Z', C.level x = c := fun x hx => by
      simpa [hZ₀ _ ((hmem x).1 hx)] using hdiff (e x)
    have hiff : ∀ x y, C.d (Finsupp.single x 1) y ≠ 0 → C.level x = C.level y →
        (x ∈ Z' ↔ y ∈ Z') := fun x y hxy heq => by
      obtain ⟨φ, f, h1, h2, h3, h4, h5⟩ := exists_domain_of_entry_of_level_eq i₀ hz
        A.toNearlySymmetricData hJ hL (x := e x) (y := e y) (by rwa [← hd]) (by simpa using heq)
      rw [hmem, hmem]
      exact hZ _ _ φ f h1 h2 h3 h4 h5
    exact ⟨hlev, fun x hx y hxy hy => (hiff x y hxy ((hlev x hx).trans hy.symm)).1 hx,
      fun y hy x hxy hx => (hiff x y hxy (hx.trans (hlev y hy).symm)).2 hy⟩
  obtain ⟨hXl, hXo, hXi⟩ := hcarry X hX₀ hX
  obtain ⟨hYl, hYo, hYi⟩ := hcarry Y hY₀ hY
  have hmem : c ∈ levelSupport C := by
    obtain ⟨d, v, hv, -, hb⟩ := exists_cycle_of_odd_card C _ hXl hXo hXi (by simpa using hXodd)
    refine ⟨d, nontrivial_of_ne (Submodule.Quotient.mk ⟨v, hv⟩) 0 fun h => ?_⟩
    have h' := (Submodule.Quotient.mk_eq_zero _).1 h
    obtain ⟨x, -, hx⟩ := hb v h'
    exact hx rfl
  obtain hc : c = (Knot.genus K : ℤ) :=
    le_antisymm (le_genus_of_mem_levelSupport hC hmem) hgenus
  intro hXY
  refine not_disjoint_of_odd_card C _ _ hXl hYl hXo hXi hYo hYi (by simpa using hXodd)
    (by simpa using hYodd) (fun d d' h h' => ?_) (fun d u v hu hv => ?_)
    ((Finset.disjoint_map _).2 hXY)
  · obtain ⟨φ⟩ := nonempty_gradedPieceHomology_equiv_gridHomology hC hG i d c
    obtain ⟨φ'⟩ := nonempty_gradedPieceHomology_equiv_gridHomology hC hG i d' c
    refine hone d d' ?_ ?_
    · rw [← hc]; exact φ.toEquiv.nontrivial_congr.1 h
    · rw [← hc]; exact φ'.toEquiv.nontrivial_congr.1 h'
  · obtain ⟨φ⟩ := nonempty_gradedPieceHomology_equiv_gridHomology hC hG i d c
    have huniq' : ∀ u v : G.gridHomology (ZMod 2) (fun _ => 1) {i} d fun _ => (c : ℚ),
        u ≠ 0 → v ≠ 0 → u = v := by
      rw [hc]; exact huniq d
    exact φ.injective (huniq' _ _ (fun h => hu (φ.injective (h.trans φ.map_zero.symm)))
      fun h => hv (φ.injective (h.trans φ.map_zero.symm)))

end FloerAnalysis.Grid

end
