/-
The combinatorial integral without normalisation depends on the numbers of maxima.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.NuReduced
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.Redraw
import Canon.Lemmas.StatementNotions.Kontsevich.AnyAssociator
import Canon.Lemmas.StatementNotions.Kontsevich.Maxima

/-!
# The combinatorial integral and the maxima of the diagram

Without its normalisation the combinatorial integral is no invariant of framed links: two diagrams
of one framed link have the same value exactly when every component has as many maxima in one as in
the other, and every framed link with a component has diagrams in which these numbers differ.  Both
hold for every associator.

The numbers are read from the term of degree two.  There the value at the hump is a twenty-fourth
of the diagram of two crossing chords, and for each maximum of a component this is added on the
circle of that component.  Diagrams with different numbers arise when a positive and a negative
curl are put on a strand.

## Main results

* `Checks.MaximaDependence.crossCoeff_combinatorialIntegral`: the term of degree two.
* `Checks.MaximaDependence.combinatorialIntegral_eq_iff`: when two diagrams have the same value.
* `Checks.MaximaDependence.exists_combinatorialIntegral_ne`: two diagrams of one framed link with
  different values.
-/

open Autonomous.WordCat TangleB
open scoped Manifold

namespace Checks.MaximaDependence

open ChordDiagram Kontsevich Kontsevich.ParenthesizedDiagram
  SkeinStructure.LoopExpansion StatementNotions.CombinatorialKontsevich StrandChord

section Coefficient

variable {k : ℕ} {R : Type*} [CommRing R]

/-- On one circle no unframed diagram with one chord is left. -/
theorem eq_zero_of_mem_degree_one {x : ReducedSpace R 1} (hx : x ∈ ReducedSpace.degree R 1 1) :
    x = 0 := by
  have h : ReducedSpace.degree R 1 1 ≤ ⊥ := Submodule.span_le.2 <| by
    rintro _ ⟨D, hD, rfl⟩
    have h : ∀ D ∈ OnCircles.ofOrder 1 1, D.HasIsolatedChord := by decide
    exact ReducedSpace.of_eq_zero_of_hasIsolatedChord R (h D (OnCircles.mem_ofOrder.2 hD))
  exact h hx

/-- On one circle the unframed diagrams with two chords are multiples of two crossing chords. -/
theorem exists_eq_smul_cross {x : ReducedSpace R 1} (hx : x ∈ ReducedSpace.degree R 1 2) :
    ∃ r : R, r • ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) = x := by
  have h : ReducedSpace.degree R 1 2 ≤
      R ∙ ReducedSpace.of R (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) := Submodule.span_le.2 <| by
    rintro _ ⟨D, hD, rfl⟩
    have h : ∀ D ∈ OnCircles.ofOrder 1 2,
        D = OnCircles.mk ![[0, 1, 0, 1]] (by decide) ∨ D.HasIsolatedChord := by decide
    rcases h D (OnCircles.mem_ofOrder.2 hD) with h | h
    · exact h ▸ Submodule.mem_span_singleton_self _
    · exact ReducedSpace.of_eq_zero_of_hasIsolatedChord R h ▸ zero_mem _
  exact Submodule.mem_span_singleton.1 (h hx)

variable (R) in
/-- The coefficient of the diagram of two chords that cross on the circle `c`, among the unframed
diagrams. -/
noncomputable def crossCoeff (c : Fin k) : ReducedSpace R k →ₗ[R] R :=
  (ReducedSpace.exists_linearMap_cross R c).choose

/-- The coefficient on the classes of the diagrams. -/
theorem crossCoeff_of (c : Fin k) {w : Fin k → List ℕ} (h : IsCode w) :
    crossCoeff R c (ReducedSpace.of R (OnCircles.mk w h)) =
      if (∀ c', c' ≠ c → w c' = []) ∧ isCross (w c) = true then 1 else 0 :=
  (ReducedSpace.exists_linearMap_cross R c).choose_spec w h

/-- **Degree two of a connected sum**: the coefficient of two crossing chords on a circle adds
up. -/
theorem crossCoeff_connectedSum_two {a : Completed R 1} {x : Completed R k}
    (ha : (a 0 : ReducedSpace R 1) = 1)
    (hx : (x 0 : ReducedSpace R k) = ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty))
    (i c : Fin k) :
    crossCoeff R c (Completed.connectedSum i a x 2 : ReducedSpace R k) =
      (if i = c then crossCoeff R 0 (a 2 : ReducedSpace R 1) else 0) +
        crossCoeff R c (x 2 : ReducedSpace R k) := by
  rw [Completed.connectedSum_apply, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    eq_zero_of_mem_degree_one (a (0 + 1)).2, map_zero, LinearMap.zero_apply, zero_add, map_add,
    add_comm]
  congr 1
  · obtain ⟨r, hr⟩ := exists_eq_smul_cross (a 2).2
    have hu : IsCode (k := 1) ![[0, 1, 0, 1]] := by decide
    have h : (∀ c', c' ≠ c → sumWords i ![[0, 1, 0, 1]] (fun _ : Fin k => []) c' = []) ∧
        isCross (sumWords i ![[0, 1, 0, 1]] (fun _ : Fin k => []) c) = true ↔ i = c := by
      constructor
      · rintro ⟨-, h⟩
        by_contra hne
        rw [sumWords_of_ne _ _ _ (Ne.symm hne)] at h
        exact Bool.false_ne_true h
      · rintro rfl
        refine ⟨fun c' hc => by rw [sumWords_of_ne _ _ _ hc]; rfl, ?_⟩
        rw [sumWords_self]
        rfl
    show crossCoeff R c (ReducedSpace.connectedSum i (a 2 : ReducedSpace R 1)
      (x 0 : ReducedSpace R k)) = _
    rw [← hr, hx, map_smul, map_smul, LinearMap.smul_apply, map_smul,
      ReducedSpace.connectedSum_of_mk,
      ReducedSpace.ofWords_of_isCode R (hu.sumWords i isCode_empty), crossCoeff_of, crossCoeff_of,
      if_pos (by decide : (∀ c' : Fin 1, c' ≠ 0 → _) ∧ _)]
    simp only [h, smul_eq_mul, mul_ite, mul_one, mul_zero]
  · rw [ha]
    exact congrArg _ (ReducedSpace.connectedSum_of_empty i _)

/-- A connected sum begins with the diagram without chords when both series do. -/
theorem connectedSum_apply_zero {a : Completed R 1} {x : Completed R k}
    (ha : (a 0 : ReducedSpace R 1) = 1)
    (hx : (x 0 : ReducedSpace R k) = ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty))
    (i : Fin k) : (Completed.connectedSum i a x 0 : ReducedSpace R k) =
      ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty) := by
  rw [Completed.connectedSum_apply, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ha, hx]
  exact ReducedSpace.connectedSum_of_empty i _

/-- A power begins with the diagram without chords when the series does, and its coefficient of two
crossing chords is a multiple. -/
theorem crossCoeff_pow_two {a : Completed R 1} (ha : (a 0 : ReducedSpace R 1) = 1) (n : ℕ) :
    ((a ^ n) 0 : ReducedSpace R 1) = 1 ∧
      crossCoeff R 0 ((a ^ n) 2 : ReducedSpace R 1) =
        n • crossCoeff R 0 (a 2 : ReducedSpace R 1) := by
  induction n with
  | zero =>
    rw [pow_zero, Completed.one_apply, Completed.one_apply, if_pos rfl, if_neg two_ne_zero,
      map_zero, zero_smul]
    exact ⟨rfl, rfl⟩
  | succ n ih =>
    rw [pow_succ', Completed.mul_eq_connectedSum]
    refine ⟨connectedSum_apply_zero ha ih.1 0, ?_⟩
    rw [crossCoeff_connectedSum_two ha ih.1, if_pos rfl, ih.2, succ_nsmul']

/-- The coefficient of two crossing chords on a circle, after powers of a series have been joined
to all circles. -/
theorem crossCoeff_foldr_connectedSum {a : Completed R 1} {x : Completed R k}
    (ha : (a 0 : ReducedSpace R 1) = 1)
    (hx : (x 0 : ReducedSpace R k) = ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty))
    (m : Fin k → ℕ) (c : Fin k) :
    crossCoeff R c ((List.finRange k).foldr (fun i y => Completed.connectedSum i (a ^ m i) y) x 2 :
        ReducedSpace R k) =
      m c • crossCoeff R 0 (a 2 : ReducedSpace R 1) + crossCoeff R c (x 2 : ReducedSpace R k) := by
  have key : ∀ l : List (Fin k),
      ((l.foldr (fun i y => Completed.connectedSum i (a ^ m i) y) x) 0 : ReducedSpace R k) =
          ReducedSpace.of R (OnCircles.mk (fun _ => []) isCode_empty) ∧
        crossCoeff R c (l.foldr (fun i y => Completed.connectedSum i (a ^ m i) y) x 2 :
            ReducedSpace R k) =
          (l.map fun i => if i = c then m i else 0).sum • crossCoeff R 0 (a 2 : ReducedSpace R 1) +
            crossCoeff R c (x 2 : ReducedSpace R k) := by
    intro l
    induction l with
    | nil => exact ⟨hx, by simp⟩
    | cons i l ih =>
      have hp := crossCoeff_pow_two ha (m i)
      refine ⟨connectedSum_apply_zero hp.1 ih.1 i, ?_⟩
      rw [List.foldr_cons, crossCoeff_connectedSum_two hp.1 ih.1, ih.2, hp.2, List.map_cons,
        List.sum_cons, add_smul, add_assoc]
      split_ifs <;> simp
  rw [(key _).2, ← Fin.sum_univ_def, Finset.sum_ite_eq' Finset.univ c, if_pos (Finset.mem_univ c)]

end Coefficient

section Words

/-- A closed word that is not empty has the morphism of a closed word with two more maxima: a
positive and a negative curl are put on the first strand. -/
theorem exists_wordEq_numCaps {W : List (Slab RibbonCat.sig)}
    (hp : IsPath (S := RibbonCat.sig) [] W []) (hW : W ≠ []) :
    ∃ W', Plat.WordEq [] [] W W' ∧ Plat.numCaps W' = Plat.numCaps W + 2 := by
  match W, hW, hp with
  | ⟨L, g, R⟩ :: w, _, hp =>
    obtain ⟨hs, hw⟩ := hp
    cases g with
    | box g => simp [Slab.src, Gen.dom] at hs
    | cap s => simp [Slab.src, Gen.dom] at hs
    | cup s =>
      obtain ⟨rfl, rfl⟩ : L = [] ∧ R = [] := by simpa [Slab.src, Gen.dom] using hs
      have ht : (⟨[], .cup s, []⟩ : Slab RibbonCat.sig).tgt = [] ++ s :: [!s] := by
        simp [Slab.tgt, Gen.cod]
      have h₁ : IsPath (S := RibbonCat.sig) [] [⟨[], .cup s, []⟩] ([] ++ s :: [!s]) := ⟨rfl, ht⟩
      rw [ht] at hw
      have e := (Plat.wordEq_twist_add 1 (-1) s [] [!s]).symm.append_right hw
      rw [show twistSlabs (1 + -1) s [] [!s] = [] by simp [twistSlabs], List.nil_append] at e
      refine ⟨_, e.append_left h₁, ?_⟩
      simp only [Plat.numCaps_append]
      simp [Plat.numCaps, twistSlabs, curlSlabs]
      omega

/-- The maxima of a diagram of a tangle are those of the word of the tangle. -/
theorem sum_numMaxima_eq_numCaps {k : ℕ} {D : ParenthesizedDiagram k} {T : TangleB 0 k}
    {W : List (Slab RibbonCat.sig)} (hD : D.Draws T) (hW : T.IsMorseWord W) :
    ∑ c, D.numMaxima c = Plat.numCaps W := by
  rw [← (isMorseWord_slabWord hD).unique hW, ← D.maxima_eq_numCaps, sum_numMaxima]
  show _ = Level.Shape.numCaps D.levels
  induction D.levels with
  | nil => rfl
  | cons l ls ih =>
    rw [List.countP_cons, ih]
    cases l <;> rfl

/-- **Every framed link has diagrams with different numbers of maxima.** -/
theorem exists_numMaxima_ne {k : ℕ} (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k)
    (hk : k ≠ 0) : ∃ D D' : ParenthesizedDiagram k, D.Presents L ∧ D'.Presents L ∧
      ∃ c, D.numMaxima c ≠ D'.numMaxima c := by
  obtain ⟨T, W, hW, hboard, hiso⟩ := exists_isMorseWord_boardNumber_eq L
  have hp : IsPath (S := RibbonCat.sig) [] W [] := by
    have := hW.isPath
    rwa [show T.botWord = [] from TangleB.faceWord_of_no_arcs _ false,
      show T.topWord = [] from TangleB.faceWord_of_no_arcs _ true] at this
  obtain ⟨W', e, hn⟩ := exists_wordEq_numCaps hp fun h => hk (eq_zero_of_isMorseWord_nil (h ▸ hW))
  obtain ⟨T', hW', hboard', hiso'⟩ := exists_isMorseWord_of_wordEq hW e
  obtain ⟨D, hD⟩ := exists_draws hW
  obtain ⟨D', hD'⟩ := exists_draws hW'
  refine ⟨D, D', ⟨fun c => ?_, T, circleLink3 T, hD, fun c t => ofBoxSpace_apply _, hiso⟩,
    ⟨fun c => ?_, T', circleLink3 T', hD', fun c t => ofBoxSpace_apply _, hiso.trans hiso'⟩, ?_⟩
  · have h := hD.selfWrithe_eq_boardNumber hW c
    rw [hboard] at h
    exact_mod_cast h.symm
  · have h := hD'.selfWrithe_eq_boardNumber hW' c
    rw [hboard', hboard] at h
    exact_mod_cast h.symm
  · by_contra! h
    have h₁ := sum_numMaxima_eq_numCaps hD hW
    have h₂ := sum_numMaxima_eq_numCaps hD' hW'
    simp only [h] at h₁
    omega

end Words

section Field

variable {K : Type*} [Field K] [CharZero K] {k : ℕ} {D D' : ParenthesizedDiagram k}
  {L L' : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
  {Φ Φ' : CompletedChordAlgebra K (Fin 3)}

/-- The coefficient of the value at the hump at two crossing chords is the rational number that an
associator with rational coefficients gives. -/
theorem crossCoeff_humpValue_eq_cast {Φ₀ : CompletedChordAlgebra ℚ (Fin 3)} (h₀ : IsAssociator ℚ Φ₀)
    (hΦ : IsAssociator K Φ) :
    crossCoeff K 0 (Space.Completed.toReduced K 1 (humpValue Φ) 2 : ReducedSpace K 1) =
      (crossCoeff ℚ 0 (Space.Completed.toReduced ℚ 1 (humpValue Φ₀) 2 : ReducedSpace ℚ 1) : K) := by
  obtain ⟨r, hr⟩ := exists_eq_smul_cross (Space.Completed.toReduced ℚ 1 (humpValue Φ₀) 2).2
  have h : (∀ c' : Fin 1, c' ≠ 0 → (![[0, 1, 0, 1]] : Fin 1 → List ℕ) c' = []) ∧
      isCross ((![[0, 1, 0, 1]] : Fin 1 → List ℕ) 0) = true := by decide
  rw [humpValue_eq hΦ (h₀.baseChange (algebraMap ℚ K)),
    ← mapCoeff_humpValue _ h₀.component_zero, Space.Completed.toReduced_mapCoeff]
  show crossCoeff K 0 (ReducedSpace.mapCoeff _ (Space.Completed.toReduced ℚ 1 (humpValue Φ₀) 2 :
    ReducedSpace ℚ 1)) = _
  rw [← hr, ReducedSpace.mapCoeff_smul, ReducedSpace.mapCoeff_of, map_smul, map_smul, crossCoeff_of,
    crossCoeff_of, if_pos h, if_pos h, smul_eq_mul, mul_one, smul_eq_mul, mul_one]
  exact eq_ratCast _ _

/-- **The value at the hump has the coefficient `1 / 24` at two crossing chords**, for every
associator. -/
theorem crossCoeff_humpValue (hΦ : IsAssociator K Φ) :
    crossCoeff K 0 (Space.Completed.toReduced K 1 (humpValue Φ) 2 : ReducedSpace K 1) = 24⁻¹ := by
  obtain ⟨Φ₀, h₀⟩ := exists_isAssociator_rat
  have h := crossCoeff_humpValue_eq_cast h₀ kzAssociator_isAssociator
  rw [toReduced_humpValue_eq_integral_hump kzAssociator_isAssociator,
    integral_apply_two_of_eq_hump Kontsevich.hump (fun _ => rfl) (fun _ _ => rfl), map_smul,
    crossCoeff_of, if_pos (by decide : (∀ c' : Fin 1, c' ≠ 0 → _) ∧ _), smul_eq_mul, mul_one,
    one_div] at h
  rw [crossCoeff_humpValue_eq_cast h₀ hΦ,
    Rat.cast_injective (α := ℂ) (h.symm.trans (by simp : (24 : ℂ)⁻¹ = ((24⁻¹ : ℚ) : ℂ)))]
  simp

/-- **The integral without normalisation counts maxima**: for every associator, its coefficient of
two chords crossing on a component is that of the normalised integral plus a twenty-fourth of the
number of maxima of the component. -/
theorem crossCoeff_combinatorialIntegral (hΦ : IsAssociator K Φ) (D : ParenthesizedDiagram k)
    (c : Fin k) :
    crossCoeff K c
        (Space.Completed.toReduced K k (D.combinatorialIntegral Φ) 2 : ReducedSpace K k) =
      D.numMaxima c / 24 + crossCoeff K c
        (Space.Completed.toReduced K k (D.normalizedCombinatorialIntegral Φ) 2 :
          ReducedSpace K k) := by
  have hν := humpValue_apply_zero hΦ.component_zero
  have hν' : (Space.Completed.toReduced K 1 (humpValue Φ) 0 : ReducedSpace K 1) = 1 := by
    rw [Space.Completed.toReduced_apply, hν, Space.toReduced_one]
  have hN : (Space.Completed.toReduced K k (D.normalizedCombinatorialIntegral Φ) 0 :
      ReducedSpace K k) = ReducedSpace.of K (OnCircles.mk (fun _ => []) isCode_empty) := by
    obtain ⟨φ, hφ⟩ := Associator.exists_isDrinfeldAssociator_one_of_algebra K
    have hΨ := isAssociator_evalChords hφ
    rw [normalizedCombinatorialIntegral_eq hΦ hΨ D, Space.Completed.toReduced_apply,
      D.normalizedCombinatorialIntegral_apply_zero hΨ.component_zero hΨ.component_one_eq_zero
        (CompletedChordAlgebra.isComulSquare_evalChords K 1 hφ.groupLike),
      Space.ofWords_of_isCode K isCode_empty, Space.toReduced_of]
  rw [← foldr_connectedSum_normalizedCombinatorialIntegral D hΦ.component_zero,
    Space.Completed.toReduced_foldr_connectedSum]
  simp only [Space.Completed.toReduced_pow]
  rw [crossCoeff_foldr_connectedSum hν' hN, crossCoeff_humpValue hΦ, nsmul_eq_mul, div_eq_mul_inv]

/-- **The integral without normalisation depends on the numbers of maxima.**  Two diagrams of one
framed link, up to isotopy, have the same integral, each computed with an associator of its own,
exactly when every component has as many maxima in one as in the other. -/
theorem combinatorialIntegral_eq_iff (hΦ : IsAssociator K Φ) (hΦ' : IsAssociator K Φ')
    (hD : D.Presents L) (hD' : D'.Presents L') (hiso : L.toLink.IsotopicB L'.toLink)
    (hfr : L.framing = L'.framing) :
    D.combinatorialIntegral Φ = D'.combinatorialIntegral Φ' ↔
      ∀ c, D.numMaxima c = D'.numMaxima c := by
  refine ⟨fun h c => ?_, combinatorialIntegral_eq_of_numMaxima hΦ hΦ' hD hD' hiso hfr⟩
  have h₁ := crossCoeff_combinatorialIntegral hΦ D c
  rw [h, crossCoeff_combinatorialIntegral hΦ' D' c,
    normalizedCombinatorialIntegral_eq_of_presents hΦ hΦ' hD hD' hiso hfr] at h₁
  have h₂ := add_right_cancel h₁
  rw [div_left_inj' (by norm_num)] at h₂
  exact_mod_cast h₂.symm

/-- **The integral without normalisation is no invariant.**  Every framed link with a component is
presented by two diagrams with different integrals, whatever associators are used for them. -/
theorem exists_combinatorialIntegral_ne (K : Type*) [Field K] [CharZero K]
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k) (hk : k ≠ 0) :
    ∃ D D' : ParenthesizedDiagram k, D.Presents L ∧ D'.Presents L ∧
      ∀ Φ Φ' : CompletedChordAlgebra K (Fin 3), IsAssociator K Φ → IsAssociator K Φ' →
        D.combinatorialIntegral Φ ≠ D'.combinatorialIntegral Φ' := by
  obtain ⟨D, D', hD, hD', c, hc⟩ := exists_numMaxima_ne L hk
  exact ⟨D, D', hD, hD', fun Φ Φ' hΦ hΦ' h =>
    hc ((combinatorialIntegral_eq_iff hΦ hΦ' hD hD' (.refl _) rfl).1 h c)⟩

end Field

end Checks.MaximaDependence
