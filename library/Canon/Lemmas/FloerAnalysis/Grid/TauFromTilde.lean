/-
The grid τ-invariant from an equivalence of the tilde complex with a tensor product.
-/
import Canon.Lemmas.GridConcordance.Hat.FiniteModel
import Canon.Lemmas.GridConcordance.Hat.ModelConsequences
import Canon.Lemmas.GridConcordance.Mirror.MirrorComplex

/-!
# Reading the grid `τ`-invariant from the tilde complex

Let `G` be a grid diagram of a knot with `n` columns and let its filtered tilde complex be
equivalent to `C ⊗ W^(n-1)`, shifted by `μ` in the Maslov grading and by `κ` in the level.  The
power of `W` cancels, so the models of `Ĉ(G)` are the shift of `C`; if the homology of `C` is in
grading zero, then `μ = 0`, and `τ(G)` is the least level of `C` plus `κ`.

## Main results

* `FloerAnalysis.Grid.equivalent_shiftComplex_of_tildeComplex`: the models of `Ĉ(G)`.
* `FloerAnalysis.Grid.eq_zero_of_isHatKnotComplex_shift`: the Maslov shift is zero.
* `FloerAnalysis.Grid.isHatTau_iff_of_tildeComplex`: the invariant.
-/

namespace FloerAnalysis.Grid

open _root_.Grid GridConcordance
open scoped Manifold

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A tensor product of a shifted complex with a power of `W` is the shift of the tensor
product. -/
theorem shiftComplex_tensor_equivalent (C : GridConcordance.FilteredComplex) (k : ℕ) (μ κ : ℤ) :
    (shiftComplex (C.tensor (wPower k)) μ κ).Equivalent
      ((shiftComplex C μ κ).tensor (wPower k)) :=
  equivalent_of_entries (C := shiftComplex (C.tensor (wPower k)) μ κ)
    (C' := (shiftComplex C μ κ).tensor (wPower k))
    (Equiv.refl (C.Generator × (Fin k → Bool)))
    (fun p => by
      change C.maslov p.1 + μ + -(lowCount p.2 : ℤ) = C.maslov p.1 + -(lowCount p.2 : ℤ) + μ
      ring)
    (fun p => by
      change C.level p.1 + κ + -(lowCount p.2 : ℤ) = C.level p.1 + -(lowCount p.2 : ℤ) + κ
      ring)
    fun _ _ => rfl

/-- The shift by zero in both gradings is the complex itself. -/
theorem shiftComplex_zero_equivalent (C : GridConcordance.FilteredComplex) :
    (shiftComplex C 0 0).Equivalent C :=
  equivalent_of_entries (C := shiftComplex C 0 0) (C' := C) (Equiv.refl C.Generator)
    (fun _ => (add_zero _).symm) (fun _ => (add_zero _).symm) fun _ _ => rfl

/-- **The models of `Ĉ(G)` from the tilde complex.**  If the tilde complex of a diagram of a knot
is a shift of `C ⊗ W^(n-1)`, every hat complex of the knot is that shift of `C`. -/
theorem equivalent_shiftComplex_of_tildeComplex {m : ℕ} {G : Diagram (m + 1)} (hG : G.Presents K)
    {C C₀ : GridConcordance.FilteredComplex} (h₀ : IsHatKnotComplex K C₀) {μ κ : ℤ}
    (e : (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ)) :
    C₀.Equivalent (shiftComplex C μ κ) :=
  equivalent_of_tensor_wPower <|
    ((tildeComplex_equivalent_tensor_wPower (i := 0) hG.comp_eq (h₀.2 _ G hG 0)).symm.trans
      e).trans (shiftComplex_tensor_equivalent C m μ κ)

/-- A hat complex of a knot has a cycle of grading zero that does not bound. -/
theorem exists_cycle_grading_zero {C₀ : GridConcordance.FilteredComplex}
    (h₀ : IsHatKnotComplex K C₀) :
    ∃ c ∈ C₀.grading 0, C₀.d c = 0 ∧ c ∉ LinearMap.range C₀.d := by
  obtain ⟨n, G, hG⟩ := h₀.1
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨-, -, f, g, h, h', f1, -, -, -, -, -, -, -, fd, gd, r, -⟩ := h₀.2 _ G hG 0
  obtain ⟨z, hz, hdz, hz1⟩ := exists_cycle_hatAugmentation_eq_one G 0
  have hdz' : GridConcordance.hatDifferential G 0 z = 0 := hdz
  refine ⟨f z, f1 0 z hz, ?_, ?_⟩
  · rw [← LinearMap.comp_apply, ← fd, LinearMap.comp_apply, hdz', map_zero]
  · rintro ⟨b, hb⟩
    have h1 := LinearMap.congr_fun r z
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, hdz', map_zero,
      add_zero, LinearMap.id_apply] at h1
    have h2 : g (f z) = GridConcordance.hatDifferential G 0 (g b) := by
      rw [← hb]
      exact LinearMap.congr_fun gd b
    have h3 := congrArg (hatAugmentation G 0) h1
    rw [map_sub, h2, hz1] at h3
    simp [GridConcordance.hatDifferential, hatAugmentation_differential] at h3

/-- **The Maslov shift is zero** when the cycles of `C` of non-zero grading bound. -/
theorem eq_zero_of_isHatKnotComplex_shift {C C₀ : GridConcordance.FilteredComplex}
    (h₀ : IsHatKnotComplex K C₀) {μ κ : ℤ}
    (hC : ∀ e : ℤ, e ≠ 0 → ∀ c ∈ C.grading e, C.d c = 0 → c ∈ LinearMap.range C.d)
    (e : C₀.Equivalent (shiftComplex C μ κ)) : μ = 0 := by
  by_contra hμ
  obtain ⟨c, hc, hdc, hnc⟩ := exists_cycle_grading_zero h₀
  obtain ⟨-, -, f, g, h, h', f1, -, -, -, -, -, -, -, fd, gd, r, -⟩ := e
  have hfc : f c ∈ C.grading (-μ) := by
    have h1 := f1 0 c hc
    simp only [GridConcordance.FilteredComplex.grading, Finsupp.mem_supported] at h1 ⊢
    intro x hx
    have h2 : C.maslov x + μ = 0 := h1 hx
    change C.maslov x = -μ
    omega
  have hdfc : C.d (f c) = 0 := by
    refine (LinearMap.congr_fun fd c).symm.trans ?_
    rw [LinearMap.comp_apply, hdc, map_zero]
    rfl
  obtain ⟨b, hb⟩ := hC (-μ) (by omega) (f c) hfc hdfc
  refine hnc ⟨g b - h c, ?_⟩
  have h1 := LinearMap.congr_fun r c
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, hdc, map_zero,
    add_zero, LinearMap.id_apply] at h1
  have h2 : g (f c) = C₀.d (g b) := by
    rw [← hb]
    exact LinearMap.congr_fun gd b
  rw [map_sub, h1, h2]
  abel

/-- The least level of a shifted complex is the shifted least level. -/
theorem isLeast_shiftComplex_iff (C : GridConcordance.FilteredComplex) (μ κ t : ℤ) :
    IsLeast {k | _root_.FilteredComplex.inducedFiltration (shiftComplex C μ κ).d
        (shiftComplex C μ κ).filtration k ≠ ⊥} t ↔
      IsLeast {k | _root_.FilteredComplex.inducedFiltration C.d C.filtration k ≠ ⊥} (t - κ) := by
  have key : ∀ k, _root_.FilteredComplex.inducedFiltration (shiftComplex C μ κ).d
      (shiftComplex C μ κ).filtration k ≠ ⊥ ↔
      _root_.FilteredComplex.inducedFiltration C.d C.filtration (k - κ) ≠ ⊥ := by
    intro k
    have hset : (shiftComplex C μ κ).filtration k = C.filtration (k - κ) := by
      ext v
      simp only [GridConcordance.FilteredComplex.filtration, Finsupp.mem_supported]
      refine forall₂_congr fun x _ => ?_
      change C.level x + κ ≤ k ↔ C.level x ≤ k - κ
      omega
    unfold _root_.FilteredComplex.inducedFiltration
    rw [hset]
    rfl
  constructor
  · rintro ⟨ht, hlow⟩
    refine ⟨(key t).1 ht, fun k hk => ?_⟩
    have h1 : k + κ ∈ {k | _root_.FilteredComplex.inducedFiltration (shiftComplex C μ κ).d
        (shiftComplex C μ κ).filtration k ≠ ⊥} := (key _).2 (by rwa [add_sub_cancel_right])
    have := hlow h1
    omega
  · rintro ⟨ht, hlow⟩
    refine ⟨(key t).2 ht, fun k hk => ?_⟩
    have := hlow ((key k).1 hk)
    omega

/-- Every knot with a grid diagram has a finitely generated hat complex. -/
theorem exists_isHatKnotComplex {n : ℕ} {G : Diagram n} (hG : G.Presents K) :
    ∃ C₀, IsHatKnotComplex K C₀ := by
  obtain ⟨m, rfl⟩ := hG.exists_add_two
  obtain ⟨C₀, hC₀, -⟩ := exists_hatModel hG 0
  exact ⟨C₀, isHatKnotComplex_of_presents hG 0 hC₀⟩

/-- **The grid `τ`-invariant from the tilde complex.**  If the tilde complex of a diagram of a
knot is a shift by `μ` and `κ` of `C ⊗ W^(n-1)`, then `τ(G)` is the least level of `C` plus
`κ`. -/
theorem isHatTau_iff_of_tildeComplex {m : ℕ} {G : Diagram (m + 1)} (hG : G.Presents K)
    {C : GridConcordance.FilteredComplex} {μ κ : ℤ}
    (e : (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ)) (t : ℤ) :
    G.IsHatTau t ↔
      IsLeast {k | _root_.FilteredComplex.inducedFiltration C.d C.filtration k ≠ ⊥} (t - κ) := by
  obtain ⟨C₀, h₀⟩ := exists_isHatKnotComplex hG
  rw [h₀.isHatTau_iff hG,
    isLeast_iff_of_filteredHomotopyEquiv
      (equivalent_shiftComplex_of_tildeComplex hG h₀ e).filteredHomotopyEquiv,
    isLeast_shiftComplex_iff]

end FloerAnalysis.Grid
