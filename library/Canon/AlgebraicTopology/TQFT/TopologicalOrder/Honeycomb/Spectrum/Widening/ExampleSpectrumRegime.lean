import Canon.AlgebraicTopology.TQFT.TopologicalOrder.Honeycomb.Spectrum

noncomputable section

namespace HoneycombSpectrumRegime

open Complex Matrix

/-- Over the infinite cell group `ℤ`, the all-ones coupling row at the trivial momentum has a
series `∑_t 1` that is not summable, and its `blochTransform` is `0`.
Catalogue: qt-con-fourier-bloch-transform-of-a-translationally-invariant-free. -/
theorem blochTransform_allOnes_int :
    blochTransform (of fun _ _ : ℤ × Unit => (1 : ℝ)) (1 : AddChar ℤ ℂ) () () = 0 := by
  simp [blochTransform]

/-- A character `t ↦ 2^t` of `ℤ`, of modulus two at `1`, is no phase `e^{i(q, r_t)}`; at it the
Bloch transform of the unit hopping `c_s ↦ c_{s+1}` is `2`, a value of modulus two.
Catalogue: qt-con-fourier-bloch-transform-of-a-translationally-invariant-free. -/
theorem exists_blochTransform_hop_eq_two :
    ∃ χ : AddChar ℤ ℂ, ‖χ 1‖ = 2 ∧
      blochTransform (of fun p q : ℤ × Unit => if q.1 = p.1 + 1 then (1 : ℝ) else 0) χ () () =
        2 := by
  refine ⟨⟨fun t => (2 : ℂ) ^ t, zpow_zero 2, fun a b => zpow_add₀ two_ne_zero a b⟩, ?_, ?_⟩
  · simp
  · simp only [blochTransform, of_apply, zero_add]
    rw [tsum_eq_single 1 (fun t ht => by simp [ht])]
    simp

/-- When `i Ã(q)` is not Hermitian, the Fourier component `fourierSpectralProjector A χ` is
`(1/2) • 1`, whatever `A` and `χ` are.
Catalogue: qt-def-fourier-component-of-the-fermionic-ground-state-spectral-pro. -/
theorem fourierSpectralProjector_of_not_isHermitian {G Λ : Type*} [AddCommGroup G] [Fintype Λ]
    [DecidableEq Λ] (A : Matrix (G × Λ) (G × Λ) ℝ) (χ : AddChar G ℂ)
    (h : ¬ (I • blochTransform A χ).IsHermitian) :
    fourierSpectralProjector A χ = (1 / 2 : ℂ) • 1 := by
  unfold fourierSpectralProjector
  exact (congrArg (fun X => (1 / 2 : ℂ) • (1 - X))
    (cfc_apply_of_not_predicate (R := ℝ) (f := Real.sign) (I • blochTransform A χ) h)).trans
    (by rw [sub_zero])

/-- One cell, one position type, the coupling `A = 1` (not skew-symmetric): `Ã(q) = 1`, so
`i Ã(q) = i` is not Hermitian, and `fourierSpectralProjector A 1` is `(1/2) • 1`, which is not
idempotent, hence no projector.
Catalogue: qt-def-fourier-component-of-the-fermionic-ground-state-spectral-pro. -/
theorem fourierSpectralProjector_one_unit :
    fourierSpectralProjector (1 : Matrix (Unit × Unit) (Unit × Unit) ℝ) (1 : AddChar Unit ℂ) =
        (1 / 2 : ℂ) • 1 ∧
      ¬ IsIdempotentElem
        (fourierSpectralProjector (1 : Matrix (Unit × Unit) (Unit × Unit) ℝ)
          (1 : AddChar Unit ℂ)) := by
  have hB : blochTransform (1 : Matrix (Unit × Unit) (Unit × Unit) ℝ) (1 : AddChar Unit ℂ) =
      1 := by
    ext a b
    simp [blochTransform]
  have hnh : ¬ (I • blochTransform (1 : Matrix (Unit × Unit) (Unit × Unit) ℝ)
      (1 : AddChar Unit ℂ)).IsHermitian := by
    rw [hB]
    intro h
    have h1 := congrFun (congrFun h ()) ()
    simp at h1
    have h2 := congrArg Complex.im h1
    norm_num at h2
  have hval := fourierSpectralProjector_of_not_isHermitian _ _ hnh
  refine ⟨hval, ?_⟩
  rw [hval]
  intro h
  have h1 := congrFun (congrFun h ()) ()
  simp at h1

/-- The nilpotent matrix `P = [[0, 1], [0, 0]]`, neither Hermitian nor of trace one, has
`blochVector P = (1, 0, 0)`, yet `P` is not `(1 + m · σ)/2` for that vector `m`.
Catalogue: qt-def-fourier-component-of-the-fermionic-ground-state-spectral-pro. -/
theorem blochVector_nilpotent :
    blochVector !![0, 1; 0, 0] = ![1, 0, 0] ∧
      !![(0 : ℂ), 1; 0, 0] ≠ (1 / 2 : ℂ) • (1 + ∑ k : Fin 3,
        ((blochVector !![0, 1; 0, 0] k : ℝ) : ℂ) •
          (![!![0, 1; 1, 0], !![0, -I; I, 0], !![1, 0; 0, -1]] :
            Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) k) := by
  have hv : blochVector !![0, 1; 0, 0] = ![1, 0, 0] := by
    funext k
    fin_cases k <;> simp [blochVector, trace_fin_two]
  refine ⟨hv, ?_⟩
  rw [hv]
  intro h
  have h1 := congrFun (congrFun h 0) 0
  simp [Fin.sum_univ_three] at h1

/-- For a non-Hermitian `H` the occupied projector `occupiedProjector H` is `0`.
Catalogue: qt-con-berry-bloch-bundle-chern-number-tknn-invariant. -/
theorem occupiedProjector_of_not_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (h : ¬ H.IsHermitian) : occupiedProjector H = 0 := by
  rw [occupiedProjector]
  exact cfc_apply_of_not_predicate (R := ℝ) (f := Set.indicator (Set.Iio 0) 1) H h

/-- The Jordan block `H = [[-1, 1], [0, -1]]` is not Hermitian and has the negative eigenvalue
`-1`: its `occupiedSubspace` is not `0`, while `occupiedProjector H` is `0`, so the subspace is
not the range of the projector.
Catalogue: qt-con-berry-bloch-bundle-chern-number-tknn-invariant. -/
theorem occupiedSubspace_jordan :
    occupiedProjector !![(-1 : ℂ), 1; 0, -1] = 0 ∧
      occupiedSubspace !![(-1 : ℂ), 1; 0, -1] ≠ ⊥ ∧
      LinearMap.range (toLin' (occupiedProjector !![(-1 : ℂ), 1; 0, -1])) ≠
        occupiedSubspace !![(-1 : ℂ), 1; 0, -1] := by
  have hnh : ¬ (!![(-1 : ℂ), 1; 0, -1]).IsHermitian := by
    intro h
    have h1 := congrFun (congrFun h 1) 0
    simp at h1
  have h0 := occupiedProjector_of_not_isHermitian _ hnh
  have hv : (Pi.single 0 1 : Fin 2 → ℂ) ∈ occupiedSubspace !![(-1 : ℂ), 1; 0, -1] := by
    refine Submodule.mem_iSup_of_mem (-1 : ℝ) (Submodule.mem_iSup_of_mem (by norm_num) ?_)
    rw [Module.End.mem_eigenspace_iff, toLin'_apply]
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  have hne : occupiedSubspace !![(-1 : ℂ), 1; 0, -1] ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at hv
    have h1 := congrFun hv 0
    simp at h1
  refine ⟨h0, hne, ?_⟩
  rw [h0, map_zero, LinearMap.range_zero]
  exact hne.symm

/-- A family `H(θ)` of matrices none of which is Hermitian has spectral Chern number `0`: every occupied
projector is the default `0`.
Catalogue: qt-con-berry-bloch-bundle-chern-number-tknn-invariant. -/
theorem occupiedChern_of_forall_not_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    (H : ℝ × ℝ → Matrix n n ℂ) (h : ∀ θ, ¬ (H θ).IsHermitian) : spectralChernNumber (fun θ => occupiedProjector (H θ)) = 0 := by
  have hP : (fun θ => occupiedProjector (H θ)) = fun _ => 0 :=
    funext fun θ => occupiedProjector_of_not_isHermitian _ (h θ)
  have h0 : (of fun _ _ => (0 : ℂ) : Matrix n n ℂ) = 0 := by
    ext
    simp
  rw [hP]
  simp [spectralChernNumber, h0]

end HoneycombSpectrumRegime

end
