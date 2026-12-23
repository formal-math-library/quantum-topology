import Canon.Geometry.Manifold.GenericMap.CuspMorse
import Canon.Geometry.Manifold.GenericMap.Cerf.Sanity

/-!
# Tests for the Cusp and 2D Morse strata

* Both strata are strata of the refined stratification in coordinates
  `Manifold.JetSpace.strataInCoordinates`; they are
  disjoint and consist of jets of corank one.
* The normal form of a path of cusps, `(x₀³ ± x₀x₁, x₁, x₂)`, has its jet at the origin in the
  Cusp stratum only; the normal form of a path of 2D Morse points, `(x₀, ± x₀² ± x₁², x₂)`, in
  the 2D Morse stratum only.
* The jets of the other singularities lie in neither stratum: the fold, the swallowtail (which
  has the second-order type of the cusp), the cusp inversion, the cusp flip and the 2D Morse
  relation (which have the first-order types of the cusp and of the 2D Morse point), and the
  jets of the identity.
-/

noncomputable section

namespace Manifold

namespace CuspMorseSanity

open Set JetSpace StrataSanity
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-! ### The two strata among the strata of the refined stratification -/

/-- The Cusp stratum and the 2D Morse stratum are strata of the refined Thom–Boardman
stratification of the `4`-jets of maps to `ℝ² × I`. -/
theorem cuspMorseStratum_mem_strataInCoordinates (b : Bool) :
    (cuspMorseStratum b : Set (JetSpace I 𝓘(ℝ, Fin 3 → ℝ) M (Fin 3 → ℝ) 4)) ∈
      strataInCoordinates := by
  cases b
  · exact Or.inl (Or.inl (Or.inr ⟨_, by simp, 0, by norm_num, rfl⟩))
  · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, by simp, rfl⟩)))

/-- The Cusp stratum and the 2D Morse stratum are disjoint: their jets have different first-order
types, `[001]` and `[011]`. -/
theorem disjoint_cuspMorseStratum :
    Disjoint (cuspMorseStratum false : Set (JetSpace I 𝓘(ℝ, Fin 3 → ℝ) M (Fin 3 → ℝ) 4))
      (cuspMorseStratum true) := by
  rw [Set.disjoint_left]
  rintro σ ⟨h2, -⟩ hm
  exact absurd (flagStratum_unique h2.1 hm.1).2.1 (by norm_num)

/-- The jets of both strata have a differential of corank one. -/
theorem cuspMorseStratum_subset_thomBoardmanStratum (b : Bool) :
    (cuspMorseStratum b : Set (JetSpace I 𝓘(ℝ, Fin 3 → ℝ) M (Fin 3 → ℝ) 4)) ⊆
      truncate (show 1 ≤ 4 by norm_num) ⁻¹' thomBoardmanStratum 1 := by
  intro σ hσ
  cases b
  · have h := isCorankOne_foldFlagStratum 0 1 hσ.1
    rwa [mem_preimage, truncate_truncate] at h
  · have h := isCorankOne_morseFlagStratum 0 0 0 hσ
    rwa [mem_preimage, truncate_truncate] at h

/-- A `4`-jet whose `2`-jet has a second-order type `(a, c)` over `S_(0,0,1)` other than `(0, 1)`
lies in neither stratum. -/
theorem notMem_cuspMorseStratum_of_mem_foldFlagStratum
    {σ : JetSpace I 𝓘(ℝ, Fin 3 → ℝ) M (Fin 3 → ℝ) 4} {a c : ℕ}
    (h : truncate (show 2 ≤ 4 by norm_num) σ ∈ foldFlagStratum a c) (hac : ¬(a = 0 ∧ c = 1))
    (b : Bool) : σ ∉ cuspMorseStratum b := by
  intro hσ
  cases b
  · exact hac (foldFlagStratum_unique h hσ.1)
  · exact absurd (flagStratum_unique h.1 hσ.1).2.1 (by norm_num)

/-- A `4`-jet whose `2`-jet has a second-order type `(a, c, d)` over `S_(0,1,1)` other than
`(0, 0, 0)` lies in neither stratum. -/
theorem notMem_cuspMorseStratum_of_mem_morseFlagStratum
    {σ : JetSpace I 𝓘(ℝ, Fin 3 → ℝ) M (Fin 3 → ℝ) 4} {a c d : ℕ}
    (h : truncate (show 2 ≤ 4 by norm_num) σ ∈ morseFlagStratum a c d)
    (hacd : ¬(a = 0 ∧ c = 0 ∧ d = 0)) (b : Bool) : σ ∉ cuspMorseStratum b := by
  intro hσ
  cases b
  · exact absurd (flagStratum_unique h.1 hσ.1.1).2.1 (by norm_num)
  · exact hacd (morseFlagStratum_unique h hσ)

/-- A `4`-jet whose `3`-jet has the Thom–Boardman symbol `(1, 1, r)` with `r ≠ 0` is not in the
Cusp stratum. -/
theorem notMem_cuspMorseStratum_false_of_mem_boardmanStratumThree
    {σ : JetSpace I 𝓘(ℝ, Fin 3 → ℝ) M (Fin 3 → ℝ) 4} {r : ℕ}
    (h : truncate (show 3 ≤ 4 by norm_num) σ ∈ boardmanStratumThree r) (hr : r ≠ 0) :
    σ ∉ cuspMorseStratum false :=
  fun hσ => hr (boardmanStratumThree_unique h hσ.2)

/-! ### The normal forms -/

/-- The normal form of a path of cusps (Proposition 1.19): `(x₀³ ± x₀x₁, x₁, x₂)`. -/
def cuspMap (ε : ℤˣ) : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ :=
  ⟨fun x => ![x 0 ^ 3 + ((ε : ℤ) : ℝ) * x 0 * x 1, x 1, x 2],
    (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop).contMDiff⟩

/-- The normal form of a path of 2D Morse points (Proposition 1.22): `(x₀, ± x₀² ± x₁², x₂)`. -/
def morseMap (ε : ℤˣ × ℤˣ) : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ :=
  ⟨fun x => ![x 0, ((ε.1 : ℤ) : ℝ) * x 0 ^ 2 + ((ε.2 : ℤ) : ℝ) * x 1 ^ 2, x 2],
    (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop).contMDiff⟩

/-- The normal form of a path of folds: `(± x₀², x₁, x₂)`. -/
def foldMap (ε : ℤˣ) : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ :=
  ⟨fun x => ![((ε : ℤ) : ℝ) * x 0 ^ 2, x 1, x 2],
    (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop).contMDiff⟩

/-- The swallowtail: `(± x₀⁴ + x₁x₀ ± x₂x₀², x₁, x₂)`. -/
def swallowtailMap (ε : ℤˣ × ℤˣ) :
    C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ :=
  ⟨fun x => ![((ε.1 : ℤ) : ℝ) * x 0 ^ 4 + x 1 * x 0 + ((ε.2 : ℤ) : ℝ) * x 2 * x 0 ^ 2, x 1, x 2],
    (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop).contMDiff⟩

/-- The cusp inversion: `(x₀³ ± x₂x₀ ± x₁²x₀, x₁, x₂)`. -/
def cuspInversionMap (ε : ℤˣ × ℤˣ) :
    C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ :=
  ⟨fun x => ![x 0 ^ 3 + ((ε.1 : ℤ) : ℝ) * x 2 * x 0 + ((ε.2 : ℤ) : ℝ) * x 1 ^ 2 * x 0, x 1, x 2],
    (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop).contMDiff⟩

/-- The cusp flip: `(x₀, x₁³ ± x₁x₀ ± x₁²x₂, x₂)`. -/
def cuspFlipMap (ε : ℤˣ × ℤˣ) :
    C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ :=
  ⟨fun x => ![x 0, x 1 ^ 3 + ((ε.1 : ℤ) : ℝ) * x 1 * x 0 + ((ε.2 : ℤ) : ℝ) * x 1 ^ 2 * x 2, x 2],
    (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop).contMDiff⟩

/-- The 2D Morse relation: `(x₀, ± x₁² ± x₀x₂ ± x₀³, x₂)`. -/
def morseRelationMap (ε : ℤˣ × ℤˣ × ℤˣ) :
    C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯ :=
  ⟨fun x => ![x 0, ((ε.1 : ℤ) : ℝ) * x 1 ^ 2 + ((ε.2.1 : ℤ) : ℝ) * x 0 * x 2 +
      ((ε.2.2 : ℤ) : ℝ) * x 0 ^ 3, x 2],
    (contDiff_pi.2 fun i => by fin_cases i <;> simp <;> fun_prop).contMDiff⟩

/-- **A path of cusps.**  The `4`-jet at the origin of `(x₀³ ± x₀x₁, x₁, x₂)` lies in the Cusp
stratum and not in the 2D Morse stratum. -/
theorem jet_cuspMap_mem_cuspMorseStratum_iff (ε : ℤˣ) (b : Bool) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (cuspMap ε) 0 ∈ cuspMorseStratum b ↔ b = false := by
  have h2 : truncate (show 2 ≤ 4 by norm_num)
      (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (cuspMap ε) 0) ∈ foldFlagStratum 0 1 := by
    rw [truncate_jet]
    exact jet_cusp_mem_foldFlagStratum ε
  have h3 : truncate (show 3 ≤ 4 by norm_num)
      (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (cuspMap ε) 0) ∈ boardmanStratumThree 0 := by
    rw [truncate_jet]
    exact jet_cusp_mem_boardmanStratumThree ε
  cases b
  · exact iff_of_true ⟨h2, h3⟩ rfl
  · exact iff_of_false (fun h' => absurd (flagStratum_unique h2.1 h'.1).2.1 (by norm_num))
      (by decide)

/-- **A path of 2D Morse points.**  The `4`-jet at the origin of `(x₀, ± x₀² ± x₁², x₂)` lies in
the 2D Morse stratum and not in the Cusp stratum. -/
theorem jet_morseMap_mem_cuspMorseStratum_iff (ε : ℤˣ × ℤˣ) (b : Bool) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (morseMap ε) 0 ∈ cuspMorseStratum b ↔ b = true := by
  have h2 : truncate (show 2 ≤ 4 by norm_num)
      (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (morseMap ε) 0) ∈ morseFlagStratum 0 0 0 := by
    rw [truncate_jet]
    exact jet_morse2D_mem_morseFlagStratum ε
  cases b
  · exact iff_of_false (fun h' => absurd (flagStratum_unique h2.1 h'.1.1).2.1 (by norm_num))
      (by decide)
  · exact iff_of_true h2 rfl

/-- **A path of folds** lies in neither stratum: the `4`-jet at the origin of `(± x₀², x₁, x₂)`
has the second-order type `(0, 0)`, not `(0, 1)`. -/
theorem jet_foldMap_notMem_cuspMorseStratum (ε : ℤˣ) (b : Bool) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (foldMap ε) 0 ∉ cuspMorseStratum b := by
  refine notMem_cuspMorseStratum_of_mem_foldFlagStratum (a := 0) (c := 0) ?_ (by norm_num) b
  rw [truncate_jet]
  exact jet_fold_mem_foldFlagStratum ε

/-- **The swallowtail** lies in neither stratum: the `4`-jet at the origin of
`(± x₀⁴ + x₁x₀ ± x₂x₀², x₁, x₂)` has the first- and second-order type of a cusp, but its
intrinsic third derivative vanishes (the symbol is `(1, 1, 1)`). -/
theorem jet_swallowtailMap_notMem_cuspMorseStratum (ε : ℤˣ × ℤˣ) (b : Bool) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (swallowtailMap ε) 0 ∉ cuspMorseStratum b := by
  have h2 : truncate (show 2 ≤ 4 by norm_num)
      (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (swallowtailMap ε) 0) ∈ foldFlagStratum 0 1 := by
    rw [truncate_jet]
    exact jet_swallowtail_mem_foldFlagStratum ε
  have h3 : truncate (show 3 ≤ 4 by norm_num)
      (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (swallowtailMap ε) 0) ∈ boardmanStratumThree 1 := by
    rw [truncate_jet]
    exact jet_swallowtail_mem_boardmanStratumThree ε
  cases b
  · exact notMem_cuspMorseStratum_false_of_mem_boardmanStratumThree h3 one_ne_zero
  · exact fun h' => absurd (flagStratum_unique h2.1 h'.1).2.1 (by norm_num)

/-- **The cusp inversion** lies in neither stratum: the `4`-jet at the origin of
`(x₀³ ± x₂x₀ ± x₁²x₀, x₁, x₂)` has the second-order type `(1, 1)`. -/
theorem jet_cuspInversionMap_notMem_cuspMorseStratum (ε : ℤˣ × ℤˣ) (b : Bool) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (cuspInversionMap ε) 0 ∉ cuspMorseStratum b := by
  refine notMem_cuspMorseStratum_of_mem_foldFlagStratum (a := 1) (c := 1) ?_ (by norm_num) b
  rw [truncate_jet]
  exact jet_cuspInversion_mem_foldFlagStratum ε

/-- **The cusp flip** lies in neither stratum: the `4`-jet at the origin of
`(x₀, x₁³ ± x₁x₀ ± x₁²x₂, x₂)` has the first-order type of a 2D Morse point and the
second-order type `(0, 0, 1)`. -/
theorem jet_cuspFlipMap_notMem_cuspMorseStratum (ε : ℤˣ × ℤˣ) (b : Bool) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (cuspFlipMap ε) 0 ∉ cuspMorseStratum b := by
  refine notMem_cuspMorseStratum_of_mem_morseFlagStratum (a := 0) (c := 0) (d := 1) ?_
    (by norm_num) b
  rw [truncate_jet]
  exact jet_cuspFlip_mem_morseFlagStratum ε

/-- **The 2D Morse relation** lies in neither stratum: the `4`-jet at the origin of
`(x₀, ± x₁² ± x₀x₂ ± x₀³, x₂)` has the first-order type of a 2D Morse point and the
second-order type `(1, 0, 0)`. -/
theorem jet_morseRelationMap_notMem_cuspMorseStratum (ε : ℤˣ × ℤˣ × ℤˣ) (b : Bool) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (morseRelationMap ε) 0 ∉ cuspMorseStratum b := by
  refine notMem_cuspMorseStratum_of_mem_morseFlagStratum (a := 1) (c := 0) (d := 0) ?_
    (by norm_num) b
  rw [truncate_jet]
  exact jet_morseCubic_mem_morseFlagStratum (ε.1, ε.2.1) ((ε.2.2 : ℤ) : ℝ)

/-- **Regular points** lie in neither stratum: the `4`-jets of the identity of `ℝ³`, at every
point. -/
theorem jet_id_notMem_cuspMorseStratum (a : Fin 3 → ℝ) (b : Bool) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4
      (ContMDiffMap.id : C^∞⟮𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ; 𝓘(ℝ, Fin 3 → ℝ), Fin 3 → ℝ⟯) a ∉
        cuspMorseStratum b := by
  intro h
  have h1 := cuspMorseStratum_subset_thomBoardmanStratum b h
  have h2 := (mem_thomBoardmanStratum_iff_of_differential
    ((differential_jet_linear (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) a (le_refl 1)).trans
      coordProj_univ.symm) 1).1 h1
  simp at h2

/-! ### The paths of singular points -/

/-- The differential of `(x₀, ± x₀² ± x₁², x₂)` at a point `a` is
`u ↦ (u₀, ± 2 a₀ u₀ ± 2 a₁ u₁, u₂)`. -/
theorem differential_jet_morseMap (ε : ℤˣ × ℤˣ) (a : Fin 3 → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (u : Fin 3 → ℝ) :
    differential hk (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) k (morseMap ε) a) u =
      ![u 0, 2 * ((ε.1 : ℤ) : ℝ) * a 0 * u 0 + 2 * ((ε.2 : ℤ) : ℝ) * a 1 * u 1, u 2] := by
  rw [differential_jet_quadratic hk (morseMap ε) (morse2D_normalForm_eq ε) a]
  funext l
  fin_cases l <;> simp [coordProj_apply, coordMonomial_apply]
  ring

/-- At the points of the `x₂`-axis the `2`-jet of `(x₀, ± x₀² ± x₁², x₂)` lies in the stratum
`S_(0,1,1),(0,0,0)`. -/
theorem jet_morseMap_mem_morseFlagStratum (ε : ℤˣ × ℤˣ) {a : Fin 3 → ℝ} (h0 : a 0 = 0)
    (h1 : a 1 = 0) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 2 (morseMap ε) a ∈ morseFlagStratum 0 0 0 := by
  have hε₁ : ((ε.1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 ε.1.ne_zero
  have hε₂ : ((ε.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 ε.2.ne_zero
  have hdk : ∀ {k : ℕ} (hk : 1 ≤ k), differential hk
      (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) k (morseMap ε) a) = coordProj {0, 2} := by
    intro k hk
    ext u l
    rw [differential_jet_morseMap]
    fin_cases l <;> simp [coordProj_apply, h0, h1]
  have hd := hdk one_le_two
  have hD := iteratedDerivative_two_jet_quadratic (le_refl 2) (morseMap ε)
    (morse2D_normalForm_eq ε) a
  refine mem_morseFlagStratum_zero_zero_zero (Module.finrank_fin_fun ℝ) ?_ ?_
    (v := Pi.single 1 1) ?_ ?_
  · rw [truncate_jet]
    exact (mem_flagStratum_iff_of_differential (hdk le_rfl) 0 1 1).2 (by decide)
  · intro u hu hw
    rw [hd] at hu
    have hu2 : u 2 = 0 := by simpa [coordProj_apply] using hu 1
    have key : ∀ w : Fin 3 → ℝ, w 2 = 0 →
        ((ε.1 : ℤ) : ℝ) * (u 0 * w 0) + ((ε.2 : ℤ) : ℝ) * (u 1 * w 1) +
          (((ε.1 : ℤ) : ℝ) * (w 0 * u 0) + ((ε.2 : ℤ) : ℝ) * (w 1 * u 1)) = 0 := by
      intro w hw2
      have h1 := hw w (by
        rw [hd]
        intro i
        fin_cases i <;> simp [coordProj_apply, hw2])
      rw [hd, mem_range_coordProj] at h1
      have h2 := h1 1 (by decide)
      rw [hD] at h2
      simpa [coordMonomial_apply] using h2
    have k0 := key (Pi.single 0 1) (by simp)
    have k1 := key (Pi.single 1 1) (by simp)
    simp at k0 k1
    funext i
    fin_cases i
    · simpa [hε₁] using k0
    · simpa [hε₂] using k1
    · exact hu2
  · rw [hd, coordProj_eq_zero_iff]
    intro i hi
    fin_cases i <;> simp_all
  · rw [hd, mem_range_coordProj]
    intro h
    have h0 := h 1 (by decide)
    rw [hD] at h0
    simp [coordMonomial_apply, hε₂] at h0

/-- **The 2D Morse points form a path.**  The `4`-jet of `(x₀, ± x₀² ± x₁², x₂)` at a point `a`
lies in the 2D Morse stratum exactly when `a` lies on the `x₂`-axis: the 2D Morse points of this
map are the points `(0, 0, t)`, a path in the direction of `I`. -/
theorem jet_morseMap_mem_cuspMorseStratum_true_iff (ε : ℤˣ × ℤˣ) (a : Fin 3 → ℝ) :
    jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (morseMap ε) a ∈ cuspMorseStratum true ↔
      a 0 = 0 ∧ a 1 = 0 := by
  have hε₁ : ((ε.1 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 ε.1.ne_zero
  have hε₂ : ((ε.2 : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 ε.2.ne_zero
  constructor
  · intro h
    have hflag : truncate one_le_two (truncate (show 2 ≤ 4 by norm_num)
        (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (morseMap ε) a)) ∈ flagStratum 0 1 1 := h.1
    rw [truncate_jet, truncate_jet] at hflag
    have hs := hflag.1.2
    simp only [LinearMap.corankLocus, mem_ofPred_eq] at hs
    by_contra hne
    have hsurj : Function.Surjective (((ContinuousLinearMap.pi fun i : Fin 2 =>
        (ContinuousLinearMap.proj i.succ : (Fin 3 → ℝ) →L[ℝ] ℝ)).comp (differential le_rfl
          (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 1 (morseMap ε) a)) :
            (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] Fin 2 → ℝ) := by
      intro y
      by_cases ha : a 0 = 0
      · have ha1 : a 1 ≠ 0 := fun h1 => hne ⟨ha, h1⟩
        refine ⟨![0, y 0 / (2 * ((ε.2 : ℤ) : ℝ) * a 1), y 1], ?_⟩
        funext i
        fin_cases i
        · simp [differential_jet_morseMap, ha]
          field_simp
        · simp [differential_jet_morseMap]
      · refine ⟨![y 0 / (2 * ((ε.1 : ℤ) : ℝ) * a 0), 0, y 1], ?_⟩
        funext i
        fin_cases i
        · simp [differential_jet_morseMap]
          field_simp
        · simp [differential_jet_morseMap]
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hs
    norm_num at hs
  · rintro ⟨h0, h1⟩
    change truncate (show 2 ≤ 4 by norm_num)
      (jet 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) 4 (morseMap ε) a) ∈ morseFlagStratum 0 0 0
    rw [truncate_jet]
    exact jet_morseMap_mem_morseFlagStratum ε h0 h1

end CuspMorseSanity

end Manifold

end
