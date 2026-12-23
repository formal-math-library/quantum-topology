import Canon.Aarhus.Integral
import Canon.Aarhus.Proofs.FramingLiftDeframed
import Canon.Lemmas.Aarhus.GaussianPerturbation
import Canon.Lemmas.Kontsevich.Milnor.InsertedLevel
import Canon.Lemmas.Kontsevich.RemoveChordSeries

/-!
# The symmetrised integral of a string link is Gaussian

Removing a strut from `σ Ž(T)` multiplies the preceding term by an entry of the matrix whose
diagonal holds half the framing numbers and whose other entries are the coefficients of the
chords between two strands in degree one of the integral of `T`: the factors `Δν` and `ν` are
killed, a framing factor adds half its framing number, and a chord between two strands is a level
inserted in the iterated integral. So the series is Gaussian and begins with `1`.

## Main results

* `Aarhus.removeChord_component_checkedStringLinkIntegral`: the removal on the terms of `Ž(T)`.
* `Aarhus.isGaussian_symmetrizedIntegral`: the series `σ Ž(T)` is Gaussian.
* `Aarhus.component_zero_gaussianPerturbation_symmetrizedIntegral`: its perturbation begins
  with `1`.
-/

noncomputable section

namespace Aarhus

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram Jacobi.colouredOpenAlgebra Kontsevich
  Kontsevich.stringLinkIntegral

/-- The removal of a chord kills every combination of diagrams in which no edge joins two
legs. -/
theorem removeChord_eq_zero_of_mem_chordFree {S : Type} [Fintype S] [DecidableEq S]
    {κ : S → SiteKind} (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) (a b : S)
    {x : TangleSpace ℂ κ} (hx : x ∈ chordFree κ) : removeChord hκ a b x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [removeChord_of, splitSum]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h : D.IsNodeColoring c
    · rw [dif_pos h, LinearMap.comp_apply, LinearMap.lsmul_apply, chordCount_of,
        if_neg, zero_smul]
      rintro ⟨hV, hn⟩
      obtain ⟨l⟩ : Nonempty (D.part c h 0).L := by
        refine Fintype.card_pos_iff.mp ?_
        rw [← sum_numLegs_eq_card, hn, sum_chordFeet]
        exact two_pos
      rcases hp : (D.part c h 0).graph.pair (Sum.inr l) with ⟨v, i⟩ | l'
      · exact (Fintype.card_eq_zero_iff.mp hV).elim v
      · exact hD l.1 l'.1 (pair_val_of_part_pair D h 0 hp)
    · rw [dif_neg h]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

variable {m : ℕ} {T : TangleB m 0}

/-- Removing a chord is a derivation of the algebra of diagrams on strands. -/
theorem removeChord_intervals_mul (a b : Fin m)
    (x y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    removeChord (intervals_ne_circledAsterisk m) a b (x * y) =
      removeChord (intervals_ne_circledAsterisk m) a b x * y +
        x * removeChord (intervals_ne_circledAsterisk m) a b y :=
  removeChord_stack (fun _ => Or.inl rfl) _ a b x y

/-- Removing a chord from the terms of the integral with framing and normalisation: the scalar
is half the framing number for `a = b`, and the coefficient of the chord in degree one
otherwise. -/
theorem removeChord_term {p : Fin m → ℝ} (hT : T.IsStringLink p) (hM : T.IsMorse)
    (w : Fin m → ℤ) {Λ : Matrix (Fin m) (Fin m) ℂ} (hdiag : ∀ i, Λ i i = w i)
    (hoff : ∀ i j, i ≠ j → Λ i j =
      chordCount ℂ (fun _ : Fin m => SiteKind.interval) i j (unframedTerm T 1))
    (a b : Fin m) :
    removeChord (intervals_ne_circledAsterisk m) a b (term T w 0) = 0 ∧
      ∀ d, removeChord (intervals_ne_circledAsterisk m) a b (term T w (d + 1)) =
        strutScalar Λ a b • term T w d := by
  classical
  obtain ⟨δ, hδ⟩ : ∃ δ : ℂ, δ = if a = b then 0 else
      chordCount ℂ (fun _ : Fin m => SiteKind.interval) a b (unframedTerm T 1) := ⟨_, rfl⟩
  have h0 : removeChord (intervals_ne_circledAsterisk m) a b (unframedTerm T 0) = 0 := by
    rw [unframedTerm_zero]
    exact removeChord_of_empty _ a b
  have h1 : ∀ d, removeChord (intervals_ne_circledAsterisk m) a b (unframedTerm T (d + 1)) =
      δ • unframedTerm T d := fun d => by
    rw [hδ]
    split_ifs with hab
    · subst hab
      rw [removeChord_unframedTerm, zero_smul]
    · exact removeChord_unframedTerm_of_ne hT hM hab d
  have hframe : ∀ l : List (Fin m),
      removeChord (intervals_ne_circledAsterisk m) a b
          (l.foldr (fun i y => frame i (w i) y) (unframedTerm T) 0) = 0 ∧
        ∀ d, removeChord (intervals_ne_circledAsterisk m) a b
            (l.foldr (fun i y => frame i (w i) y) (unframedTerm T) (d + 1)) =
          ((l.map fun i => if a = i ∧ b = i then (w i : ℂ) / 2 else 0).sum + δ) •
            l.foldr (fun i y => frame i (w i) y) (unframedTerm T) d := by
    intro l
    induction l with
    | nil => exact ⟨h0, fun d => by rw [List.map_nil, List.sum_nil, zero_add]; exact h1 d⟩
    | cons i l ih =>
      rw [List.map_cons, List.sum_cons]
      refine ⟨(removeChord_frame i (w i) ih.1 ih.2).1, fun d => ?_⟩
      rw [add_assoc]
      exact (removeChord_frame i (w i) ih.1 ih.2).2 d
  have hsum : ((List.finRange m).map fun i => if a = i ∧ b = i then (w i : ℂ) / 2 else 0).sum
      + δ = strutScalar Λ a b := by
    rw [← List.sum_toFinset _ (List.nodup_finRange m), List.toFinset_finRange, hδ, strutScalar]
    by_cases hab : a = b
    · subst hab
      simp [hdiag, div_eq_inv_mul]
    · rw [Finset.sum_eq_zero fun i _ => if_neg fun h => hab (h.1.trans h.2.symm), zero_add,
        if_neg hab, if_neg hab, hoff a b hab]
  have hframed : removeChord (intervals_ne_circledAsterisk m) a b (framedTerm T w 0) = 0 ∧
      ∀ d, removeChord (intervals_ne_circledAsterisk m) a b (framedTerm T w (d + 1)) =
        strutScalar Λ a b • framedTerm T w d := hsum ▸ hframe (List.finRange m)
  unfold term
  induction List.finRange m with
  | nil => exact hframed
  | cons i l ih => exact removeChord_normalize i _ ih.1 ih.2

/-- **The removal of a chord from the terms of `Ž(T)`.** -/
theorem removeChord_component_checkedStringLinkIntegral {p : Fin m → ℝ} (hT : T.IsStringLink p)
    (hM : T.IsMorse) (w : Fin m → ℤ) {Λ : Matrix (Fin m) (Fin m) ℂ}
    (hdiag : ∀ i, Λ i i = w i)
    (hoff : ∀ i j, i ≠ j → Λ i j =
      chordCount ℂ (fun _ : Fin m => SiteKind.interval) i j (unframedTerm T 1))
    (a b : Fin m) (d : ℕ) :
    removeChord (intervals_ne_circledAsterisk m) a b
        (GradedCompletion.component _ (d + 1) (checkedStringLinkIntegral T w)) =
      strutScalar Λ a b • GradedCompletion.component _ d (checkedStringLinkIntegral T w) := by
  have hZ : ∀ e, GradedCompletion.component _ e (stringLinkIntegral T w) = term T w e :=
    fun e => PowerSeries.coeff_mk _ _
  have hν : ∀ e, removeChord (intervals_ne_circledAsterisk m) a b
      (GradedCompletion.component _ e (parallelNu m)) = 0 := fun e =>
    removeChord_eq_zero_of_mem_chordFree _ a b (component_parallelNu_mem_chordFree m e)
  have hy : removeChord (intervals_ne_circledAsterisk m) a b
        (GradedCompletion.component _ 0 (parallelNu m * stringLinkIntegral T w)) = 0 ∧
      ∀ e, removeChord (intervals_ne_circledAsterisk m) a b
          (GradedCompletion.component _ (e + 1) (parallelNu m * stringLinkIntegral T w)) =
        strutScalar Λ a b •
          GradedCompletion.component _ e (parallelNu m * stringLinkIntegral T w) := by
    obtain ⟨hT0, hT1⟩ := removeChord_term hT hM w hdiag hoff a b
    refine ⟨?_, fun e => ?_⟩
    · rw [GradedCompletion.component_zero_mul, removeChord_intervals_mul, hν, hZ, hT0,
        zero_mul, mul_zero, add_zero]
    · simp only [GradedCompletion.component_mul]
      rw [← zero_add (strutScalar Λ a b)]
      exact map_sum_antidiagonal_of_derivation
        (LinearMap.mul ℂ (TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)))
        (removeChord (intervals_ne_circledAsterisk m) a b) _ _
        (fun x y => removeChord_intervals_mul a b x y)
        (x := fun e => GradedCompletion.component _ e (parallelNu m))
        (y := fun e => GradedCompletion.component _ e (stringLinkIntegral T w))
        (hν 0) (by rw [hZ]; exact hT0) (fun e => by rw [hν, zero_smul])
        (fun e => by rw [hZ, hZ]; exact hT1 e) e
  have hfold : ∀ l : List (Fin m),
      removeChord (intervals_ne_circledAsterisk m) a b
          (l.foldr (fun i y => normalize i 1 y) (fun e =>
            GradedCompletion.component _ e (parallelNu m * stringLinkIntegral T w)) 0) = 0 ∧
        ∀ e, removeChord (intervals_ne_circledAsterisk m) a b
            (l.foldr (fun i y => normalize i 1 y) (fun e =>
              GradedCompletion.component _ e (parallelNu m * stringLinkIntegral T w)) (e + 1)) =
          strutScalar Λ a b • l.foldr (fun i y => normalize i 1 y) (fun e =>
            GradedCompletion.component _ e (parallelNu m * stringLinkIntegral T w)) e := by
    intro l
    induction l with
    | nil => exact hy
    | cons i l ih => exact removeChord_normalize i 1 ih.1 ih.2
  rw [checkedStringLinkIntegral, GradedCompletion.component_mk, GradedCompletion.component_mk]
  exact (hfold (List.finRange m)).2 d

/-- The isomorphism `χ` is the symmetrisation along all colours. -/
theorem pbwEquiv_apply (x : TangleSpace ℂ (colourKinds m)) :
    pbwEquiv m x = symmetrizationAlong ℂ (List.finRange m) (colourKinds m)
      (fun _ => SiteKind.interval) (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht) x :=
  LinearMap.congr_fun (symmetrization_eq_symmetrizationAlong _ _ _) x

/-- The removal of a strut commutes with the inverse of symmetrisation. -/
theorem removeChord_pbwEquiv_symm (a b : Fin m)
    (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    removeChord (colourKinds_ne_circledAsterisk m) a b ((pbwEquiv m).symm y) =
      (pbwEquiv m).symm (removeChord (intervals_ne_circledAsterisk m) a b y) := by
  apply (pbwEquiv m).injective
  rw [LinearEquiv.apply_symm_apply]
  rw [pbwEquiv_apply, ← removeChord_symmetrizationAlong, ← pbwEquiv_apply,
    LinearEquiv.apply_symm_apply]

/-- **`σ Ž(T)` is Gaussian**: for a Morse string link, with the framing numbers on the diagonal
and, off it, the coefficients of the chords between two strands in degree one. -/
theorem isGaussian_symmetrizedIntegral {p : Fin m → ℝ} (hT : T.IsStringLink p) (hM : T.IsMorse)
    (w : Fin m → ℤ) {Λ : Matrix (Fin m) (Fin m) ℂ} (hsymm : Λ.IsSymm)
    (hdiag : ∀ i, Λ i i = w i)
    (hoff : ∀ i j, i ≠ j → Λ i j =
      chordCount ℂ (fun _ : Fin m => SiteKind.interval) i j (unframedTerm T 1)) :
    IsGaussian Λ (symmetrizedIntegral T w) :=
  isGaussian_of_removeChord hsymm fun a b d => by
    rw [symmetrizedIntegral, GradedCompletion.component_mk, GradedCompletion.component_mk,
      removeChord_pbwEquiv_symm,
      removeChord_component_checkedStringLinkIntegral hT hM w hdiag hoff a b d, map_smul]

/-- The symmetrisation map sends the unit to the unit. -/
theorem pbwEquiv_one (m : ℕ) :
    pbwEquiv m (1 : TangleSpace ℂ (colourKinds m)) = 1 := by
  rw [pbwEquiv_apply]
  have e := reorderingSum_eq (κ := colourKinds m) (κ' := fun _ : Fin m => SiteKind.interval)
    (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
    (fun t ht => absurd (List.mem_finRange t) ht) (fun n => (n.factorial : ℂ)⁻¹)
    (TangleDiagram.empty (Fin m))
  have hs : reorderingScalar (List.finRange m) (fun n => (n.factorial : ℂ)⁻¹)
      (TangleDiagram.empty (Fin m)) = 1 := by
    unfold reorderingScalar
    rw [← List.prod_map_mul]
    refine List.prod_eq_one fun y hy => ?_
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hy
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have h0 : ∀ E ∈ (TangleDiagram.empty (Fin m)).reorderings (List.finRange m),
      of ℂ (fun _ : Fin m => SiteKind.interval) E = 1 := fun E hE =>
    of_iso (iso_empty_of_degree_eq_zero E (by
      unfold TangleDiagram.degree
      rw [(card_of_mem_reorderings hE).1, (card_of_mem_reorderings hE).2]
      change (Fintype.card Empty + Fintype.card Empty) / 2 = 0
      simp [Fintype.card_eq_zero]))
  rw [reorderingSum_eq_smul _ _ 1 h0, hs, one_smul, one_smul] at e
  exact e.symm

/-- The series `σ Ž(T)` begins with `1`. -/
theorem component_zero_symmetrizedIntegral (T : TangleB m 0) (w : Fin m → ℤ) :
    GradedCompletion.component _ 0 (symmetrizedIntegral T w) = 1 := by
  have hZ : ∀ l : List (Fin m), l.foldr (fun i y => normalize i 1 y)
      (fun e => GradedCompletion.component _ e (parallelNu m * stringLinkIntegral T w)) 0 = 1 := by
    intro l
    induction l with
    | cons i l ih => rw [List.foldr_cons, normalize_apply_zero, ih]
    | nil =>
      have hν : GradedCompletion.component _ 0 (parallelNu m) = 1 := by
        rw [parallelNu, GradedCompletion.component_mk]
        change parallelStrands ℂ m (checkedStringLinkIntegral.lineNu 0) = 1
        rw [checkedStringLinkIntegral.lineNu, humpPower_apply_zero]
        refine (congrArg _ (connSum_empty_left ℂ _ () _ _)).trans ?_
        have : Subsingleton ((TangleDiagram.empty Unit).L → Fin m) :=
          ⟨fun f g => funext fun l => (l : Empty).elim⟩
        refine (TangleSpace.lift_of ..).trans
          ((Fintype.sum_subsingleton _ fun l => (l : Empty).elim).trans ?_)
        exact congrArg _ (mk_legs_congr _ (funext fun _ => rfl) ..)
      rw [List.foldr_nil, GradedCompletion.component_zero_mul, hν, one_mul]
      exact (PowerSeries.coeff_mk _ _).trans (term_zero T w)
  rw [symmetrizedIntegral, GradedCompletion.component_mk]
  change (pbwEquiv m).symm (GradedCompletion.component _ 0 (checkedStringLinkIntegral T w)) = 1
  rw [checkedStringLinkIntegral, GradedCompletion.component_mk]
  refine (LinearEquiv.symm_apply_eq _).mpr ((hZ _).trans ?_)
  exact (pbwEquiv_one m).symm

/-- The perturbation of `σ Ž(T)` begins with `1`. -/
theorem component_zero_gaussianPerturbation_symmetrizedIntegral (T : TangleB m 0)
    (w : Fin m → ℤ) (Λ : Matrix (Fin m) (Fin m) ℂ) :
    GradedCompletion.component _ 0 (gaussianPerturbation Λ (symmetrizedIntegral T w)) = 1 := by
  rw [gaussianPerturbation, GradedCompletion.component_zero_mul,
    component_zero_symmetrizedIntegral, mul_one, quadraticExp, GradedCompletion.component_zero_exp]

end Aarhus
