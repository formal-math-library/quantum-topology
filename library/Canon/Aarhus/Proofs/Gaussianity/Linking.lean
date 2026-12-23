import Canon.Aarhus.Proofs.FramingLiftLinking
import Canon.Aarhus.Proofs.Gaussianity.Main

/-!
# The matrix of `σ Ž(T)` is the linking matrix

The coefficient of a chord between two strands in degree one of the integral of a string link
without framing is that of `Ž(T)`, hence the linking number of the components of a closure. So
`σ Ž(T)` is Gaussian with the linking matrix of the closed link.

## Main results

* `Aarhus.chordCount_unframedTerm_one`: the two coefficients in degree one agree.
* `Aarhus.isGaussian_of_isReducedClosure`: `σ Ž(T)` is Gaussian with the linking matrix.
-/

open scoped Manifold

noncomputable section

namespace Aarhus

open Jacobi Jacobi.TangleSpace Jacobi.TangleDiagram Jacobi.colouredOpenAlgebra Kontsevich
  Kontsevich.stringLinkIntegral

/-- What is left without a chord and without anything else is the chord. -/
theorem vertexFree_removeChord {k : Type*} [CommRing k] {S : Type} [Fintype S] [DecidableEq S]
    {κ : S → SiteKind} (hκ : ∀ s, κ s ≠ SiteKind.circledAsterisk) (a b : S)
    (x : TangleSpace k κ) :
    vertexFree k κ 0 (removeChord hκ a b x) = chordCount k κ a b x := by
  refine LinearMap.congr_fun (f := (vertexFree k κ 0).comp (removeChord hκ a b))
    (TangleSpace.hom_ext fun D => ?_) x
  have hconst : D.IsNodeColoring (fun _ => (0 : Fin 2)) := fun _ => rfl
  rw [LinearMap.comp_apply, removeChord_of, splitSum, map_sum,
    Finset.sum_eq_single (fun _ => (0 : Fin 2)) (fun c _ hc => ?_)
      fun h => absurd (Finset.mem_univ _) h]
  · rw [dif_pos hconst, LinearMap.comp_apply, LinearMap.lsmul_apply, map_smul,
      TangleDiagram.of_part_of_forall_eq D _ hconst 0 (fun _ => rfl),
      TangleDiagram.of_part_of_forall_ne D _ hconst 1 (fun _ => by decide), vertexFree_of,
      if_pos ⟨rfl, rfl⟩, smul_eq_mul, mul_one]
  · by_cases h : D.IsNodeColoring c
    · rw [dif_pos h, LinearMap.comp_apply, LinearMap.lsmul_apply, map_smul, vertexFree_of,
        if_neg, smul_zero]
      rintro ⟨hV, hL⟩
      refine hc (funext fun z => ?_)
      rcases Fin.exists_fin_two.mp ⟨c z, rfl⟩ with h0 | h1
      · exact h0
      · rcases z with v | l
        · exact (Fintype.card_eq_zero_iff.mp hV).elim ⟨v, h1⟩
        · exact (Fintype.card_eq_zero_iff.mp hL).elim ⟨l, h1⟩
    · rw [dif_neg h, map_zero]

/-- **The coefficient of a chord between two strands in degree one of `Ž(T)`** is its coefficient
in the integral without framing. -/
theorem chordCount_unframedTerm_one {m : ℕ} {T : TangleB m 0} {p : Fin m → ℝ}
    (hT : T.IsStringLink p) (hM : T.IsMorse) (w : Fin m → ℤ) {a b : Fin m} (hab : a ≠ b) :
    chordCount ℂ (fun _ : Fin m => SiteKind.interval) a b
        (GradedCompletion.component _ 1 (checkedStringLinkIntegral T w)) =
      chordCount ℂ (fun _ : Fin m => SiteKind.interval) a b (unframedTerm T 1) := by
  classical
  let Λ : Matrix (Fin m) (Fin m) ℂ := fun i j => if i = j then (w i : ℂ) else
    chordCount ℂ (fun _ : Fin m => SiteKind.interval) i j (unframedTerm T 1)
  have h := removeChord_component_checkedStringLinkIntegral hT hM w (Λ := Λ)
    (fun i => if_pos rfl) (fun i j hij => if_neg hij) a b 0
  have h0 : GradedCompletion.component _ 0 (checkedStringLinkIntegral T w) =
      (1 : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) := by
    have e := congrArg (pbwEquiv m) (component_zero_symmetrizedIntegral T w)
    rw [symmetrizedIntegral, GradedCompletion.component_mk, LinearEquiv.apply_symm_apply,
      pbwEquiv_one] at e
    exact e
  have e := congrArg (vertexFree ℂ (fun _ : Fin m => SiteKind.interval) 0) h
  rw [zero_add, vertexFree_removeChord, h0, map_smul, strutScalar, if_neg hab] at e
  rw [e, smul_eq_mul]
  refine (congrArg (_ * ·) ?_).trans ((mul_one _).trans (if_neg hab))
  exact (vertexFree_of _ _ _ _).trans (if_pos ⟨rfl, rfl⟩)

/-- **The series `σ Ž(T)` is Gaussian with the linking matrix of a closure.** -/
theorem isGaussian_of_isReducedClosure {m : ℕ} {T : TangleB m 0}
    {L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
    (hS : ∃ p : Fin m → ℝ, T.IsStringLink p) (hT : T.IsMorse) (hL : L.toLink.IsMorse)
    (h : IsReducedClosure T L.toLink) :
    IsGaussian (matrixOf L) (symmetrizedIntegral T L.framing) := by
  obtain ⟨p, hp⟩ := hS
  have hoff : ∀ i j, i ≠ j → matrixOf L i j =
      chordCount ℂ (fun _ : Fin m => SiteKind.interval) i j (unframedTerm T 1) := fun i j hij => by
    rw [← chordCount_unframedTerm_one hp hT L.framing hij,
      chordCount_checkedStringLinkIntegral_one hL h hij]
    rfl
  refine isGaussian_symmetrizedIntegral hp hT L.framing ?_ (fun i => ?_) hoff
  · refine Matrix.IsSymm.ext fun i j => ?_
    by_cases hij : i = j
    · rw [hij]
    · rw [hoff i j hij, hoff j i (Ne.symm hij), chordCount, chordCount,
        show chordFeet i j = chordFeet j i from funext fun s => Nat.add_comm _ _]
  · exact congrArg Int.cast (Knot.Link.linkingMatrix_apply_self _ _ i)

end Aarhus
