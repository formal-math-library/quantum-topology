/-
The least level of a normalised grading against the grid τ-invariant.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatEquivalence
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.ALG.TensorVPower
import Canon.Lemmas.FloerAnalysis.Grid.BigradedSymmetry
import Canon.Lemmas.FloerAnalysis.Grid.LeastLevel
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.FloerAnalysis.Grid.OneBasepoint
import Canon.Lemmas.FloerAnalysis.Grid.RationalLevels
import Canon.Lemmas.FloerAnalysis.HAT.DiagramLevels
import Canon.Lemmas.GridConcordance.Mirror.Duality

/-!
# Normalised gradings give the grid τ-invariant

Let the hat complex of a diagram with one basepoint and one further point be equivalent to a
complex whose product with `W^m` is, up to shifts, the tilde complex of a grid diagram `G` of a
knot.  Then for every normalised Maslov and Alexander grading of the diagram the least level is
`τ(G)`: the symmetry makes the Alexander grading integral and removes the shift of the level, and
the Maslov grading does not enter.

## Main results

* `FloerAnalysis.Grid.exists_int_eq_of_symmetric`: symmetric levels are integral.
* `FloerAnalysis.Grid.isLeastLevel_iff_isHatTau`: the least level is `τ(G)`.
-/

open Set HeegaardFloer KnotFloer Module
open GridConcordance (tildeComplex wPower shiftComplex IsHatKnotComplex)
open _root_.Grid (Diagram)
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Grid

/-- Shifts undo one another. -/
theorem equivalent_shiftComplex_neg {C C' : GridConcordance.FilteredComplex} {c s : ℤ}
    (e : C.Equivalent (shiftComplex C' c s)) : C'.Equivalent (shiftComplex C (-c) (-s)) :=
  ((GridConcordance.equivalent_shiftComplex e (-c) (-s)).trans
    (GridConcordance.equivalent_of_entries (C := shiftComplex (shiftComplex C' c s) (-c) (-s))
      (C' := C') (Equiv.refl C'.Generator)
      (fun x => by change C'.maslov x = C'.maslov x + c + -c; ring)
      (fun x => by change C'.level x = C'.level x + s + -s; ring) fun _ _ => rfl)).symm

/-- A composite of shifts is a shift. -/
theorem shiftComplex_shiftComplex_equivalent (C : GridConcordance.FilteredComplex)
    (c s c' s' : ℤ) :
    (shiftComplex (shiftComplex C c s) c' s').Equivalent (shiftComplex C (c + c') (s + s')) :=
  GridConcordance.equivalent_of_entries (C := shiftComplex (shiftComplex C c s) c' s')
    (C' := shiftComplex C (c + c') (s + s')) (Equiv.refl C.Generator)
    (fun x => by change C.maslov x + (c + c') = C.maslov x + c + c'; ring)
    (fun x => by change C.level x + (s + s') = C.level x + s + s'; ring) fun _ _ => rfl

/-- An equivalence with a shift carries a description of a tilde complex along. -/
theorem exists_equivalent_shift_tensor {T C C' : GridConcordance.FilteredComplex} {m : ℕ}
    {μ κ c s : ℤ} (e : T.Equivalent (shiftComplex (C'.tensor (wPower m)) μ κ))
    (h : C.Equivalent (shiftComplex C' c s)) :
    ∃ μ' κ', T.Equivalent (shiftComplex (C.tensor (wPower m)) μ' κ') :=
  ⟨-c + μ, -s + κ, e.trans ((GridConcordance.equivalent_shiftComplex
    ((equivalent_tensor_wPower (equivalent_shiftComplex_neg h) m).trans
      (shiftComplex_tensor_equivalent C m (-c) (-s)).symm) μ κ).trans
    (shiftComplex_shiftComplex_equivalent _ _ _ _ _))⟩

section Integral

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {C C₀ : GridConcordance.FilteredComplex} {A : C.Generator → ℚ}
  {δ : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C.Generator →₀ ZMod 2)}

/-- A grading with symmetric bigraded homology and values in one class modulo the integers is
integral when its integral parts filter a complex with symmetric support. -/
theorem exists_int_eq_of_symmetric (h₀ : IsHatKnotComplex K C₀) {μ : ℤ}
    (e : C₀.Equivalent (shiftComplex C μ 0)) (hA : ∀ x, C.level x = ⌊A x⌋)
    (hint : ∀ x y, ∃ n : ℤ, A x - A y = n)
    (hδ : ∀ x y, δ (Finsupp.single x 1) y = if A x = A y then C.d (Finsupp.single x 1) y else 0)
    (hT : ∀ s : ℚ, ∑ᶠ d : ℤ, finrank (ZMod 2)
        (bigradedHomology δ C.maslov (fun x (_ : Fin 1) => A x) d fun _ : Fin 1 => -s) =
      ∑ᶠ d : ℤ, finrank (ZMod 2)
        (bigradedHomology δ C.maslov (fun x (_ : Fin 1) => A x) d fun _ : Fin 1 => s))
    (x : C.Generator) : ∃ n : ℤ, A x = n := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨c, hc, hdc, hnc⟩ := exists_cycle_grading_zero h₀
  obtain ⟨a, ha⟩ := levelSupport_nonempty C₀ hc hdc hnc
  have hmem : ∀ b, b ∈ levelSupport C₀ ↔ b ∈ levelSupport C := fun b => by
    rw [levelSupport_eq_of_equivalent e, mem_levelSupport_shiftComplex, sub_zero]
  have hrefl : ∀ b ∈ levelSupport C₀, -b - 1 ∈ levelSupport C₀ := fun b hb => by
    obtain ⟨s, rfl, hs⟩ :=
      (mem_levelSupport_iff_bigraded hA (fun x y _ => hint x y) hδ b).1 ((hmem b).1 hb)
    refine (hmem _).2 ((mem_levelSupport_iff_bigraded hA (fun x y _ => hint x y) hδ _).2
      ⟨-s, ?_, (finsum_finrank_bigradedHomology_ne_zero_iff (-s)).1
        ((hT s).symm ▸ (finsum_finrank_bigradedHomology_ne_zero_iff s).2 hs)⟩)
    -- `s` is the value of `A` at a generator, so it is not integral
    obtain ⟨d, hd⟩ := hs
    have hsA : ∃ y, A y = s := by
      by_contra hy
      refine (@not_nontrivial_iff_subsingleton _).2 (Submodule.Quotient.subsingleton_iff.2
        (eq_top_iff.2 fun v _ => ?_)) hd
      have hv : (v : C.Generator →₀ ZMod 2) = 0 := Finsupp.ext fun y => by
        by_contra hvy
        exact hy ⟨y, congrFun
          ((Finsupp.mem_supported _ _).1 v.2.1 (Finsupp.mem_support_iff.2 hvy)).2 0⟩
      rw [show v = 0 from Subtype.ext hv]
      exact zero_mem _
    obtain ⟨y, rfl⟩ := hsA
    have hfr : Int.fract (A y) ≠ 0 := fun h0 => by
      obtain ⟨n, hn⟩ := hint x y
      refine hne (⌊A y⌋ + n) ?_
      have := Int.fract_add_floor (A y)
      rw [h0, zero_add] at this
      push_cast
      linarith
    have h1 := Int.fract_neg hfr
    simp only [Int.fract] at h1 hfr
    have h2 : ((⌊-A y⌋ : ℤ) : ℚ) = ((-⌊A y⌋ - 1 : ℤ) : ℚ) := by push_cast; linarith
    exact_mod_cast h2
  have hstep : ∀ k : ℕ, a - k ∈ levelSupport C₀ := by
    intro k
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      have h := hrefl _ ((mem_levelSupport_neg_of_isHatKnotComplex h₀ _).1 ih)
      rwa [neg_neg, sub_sub, ← Nat.cast_succ] at h
  exact Set.infinite_of_injective_forall_mem (f := fun k : ℕ => a - k)
    (fun i j hij => by simpa using hij) hstep
    ((Set.finite_range C₀.level).subset (levelSupport_subset_range C₀))

end Integral

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {m : ℕ}
  {G : Diagram (m + 1)} {D D' : PointedDiagram} [Subsingleton (Fin D.k)] (i₀ : Fin D.k)
  {p : D.Surface} {Z' : Finset D'.Surface}
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {J' : ℝ → ∀ x : SymmetricProductSpace D'.Surface D'.d,
    TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D'.d → ℂ) x}
  {C' : GridConcordance.FilteredComplex} {μ κ : ℤ}

/-- **The least level is `τ(G)`** for all gradings normalised as `HeegaardFloer.IsGrading` asks. -/
theorem isLeastLevel_iff_isHatTau (hG : G.Presents K) (hC' : IsHatComplex D' J' Z' C')
    (e : (tildeComplex G).Equivalent (shiftComplex (C'.tensor (wPower m)) μ κ))
    (h : AreHatEquivalent D J {p} D' J' Z') (hz : D.VanishesOnPeriodic {p})
    (hz' : D'.VanishesOnPeriodic Z')
    (hconn : ∀ x y : D.Generator,
      ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (c : ℤ),
        ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ c)
    (hconn' : ∀ x y : D'.Generator,
      ∃ (φ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper))
        (x : SymmetricProductSpace D'.Surface D'.d) y) (c : ℤ),
        ∀ i, IsClassMultiplicity (range ∘ D'.lower) (range ∘ D'.upper) (D'.w i) φ c)
    {M : D.Generator → ℤ} {A : D.Generator → Fin 1 → ℚ}
    (hMA : IsGrading (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀)
      (fun _ : Fin 1 => p) J id M A) (t : ℤ) :
    IsTau.IsLeastLevel
        (minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J) A t ↔
      G.IsHatTau t := by
  classical
  have : Finite D.Generator := D.finite_generator
  obtain ⟨hM, hA, -, -, hsym⟩ := hMA
  have hp := hz.mem_offCurves (Finset.mem_singleton_self p)
  obtain ⟨L, r, hL, hAL⟩ := exists_isLevel_add_const i₀ hconn hp hA
  -- the integral parts of the Alexander grading are levels
  have hfloor : ∀ x, ⌊A x 0⌋ = L x + ⌊r⌋ := fun x => by rw [hAL, Int.floor_intCast_add]
  have hLf : D.IsLevel {p} fun x => L x + ⌊r⌋ := fun x y φ c n hc hn => by
    have := hL x y φ c n hc hn
    simpa using this
  obtain ⟨L', -, eL⟩ := (h.2.1 hz).2.2 _ hLf
  have hsq := h.1.1.d_comp_d
  have hmono := eL.1.level_le_of_mem_support
  let C := gradedHatComplex i₀ hM (fun x => L x + ⌊r⌋) hsq hmono
  have hC : IsHatComplex D J {p} C := isHatComplex_gradedHatComplex i₀ hM _ hsq hmono hLf
  obtain ⟨c, s, hCC⟩ := hC.exists_equivalent_shiftComplex hC' h hz
    (exists_hasDegreeDifference hconn) (exists_hasDegreeDifference hconn')
    (exists_class_multiplicities hconn' fun q hq => hz'.mem_offCurves hq)
  obtain ⟨μ', κ', eC⟩ := exists_equivalent_shift_tensor e hCC
  obtain ⟨C₀, h₀⟩ := exists_isHatKnotComplex hG
  have e₀ := equivalent_shiftComplex_of_tildeComplex hG h₀ eC
  -- the hat differential, also between the generators of one level
  let δ : (C.Generator →₀ ZMod 2) →ₗ[ZMod 2] (C.Generator →₀ ZMod 2) :=
    hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
    (fun _ : Fin 1 => D.w i₀) (fun _ : Fin 1 => p) J
  have hlev : ∀ x : C.Generator, C.level x = ⌊A x 0⌋ := fun x => (hfloor x).symm
  have hint : ∀ x y, ∃ n : ℤ, A x 0 - A y 0 = n := fun x y =>
    ⟨L x - L y, by rw [hAL, hAL]; push_cast; ring⟩
  have hδ : ∀ x y, δ (Finsupp.single x 1) y =
      if A x 0 = A y 0 then C.d (Finsupp.single x 1) y else 0 := fun x y => by
    rw [show C.d = D.hatDifferential J from rfl, hatDifferential_eq_one i₀]
    exact hatFloerDifferential_wz_apply hA hp x y
  have hT : ∀ u : ℚ, ∑ᶠ d : ℤ, finrank (ZMod 2)
      (bigradedHomology δ C.maslov (fun (x : C.Generator) (_ : Fin 1) => A x 0) d
        fun _ : Fin 1 => -u) =
      ∑ᶠ d : ℤ, finrank (ZMod 2)
        (bigradedHomology δ C.maslov (fun (x : C.Generator) (_ : Fin 1) => A x 0) d
          fun _ : Fin 1 => u) := fun u => by
    rw [show (fun (x : C.Generator) (_ : Fin 1) => A x 0) = A from
      funext fun x => funext fun i => by rw [Subsingleton.elim i 0]]
    have h1 := hsym fun _ => u
    rw [alexanderReflection_id] at h1
    exact h1.symm
  obtain ⟨b, hb, hdb, hnb⟩ := exists_cycle_grading_zero h₀
  have hκ : κ' = 0 := eq_zero_of_symmetric_bigraded hlev (fun x y _ => hint x y) hδ e₀
    (mem_levelSupport_neg_of_isHatKnotComplex h₀) (levelSupport_nonempty C₀ hb hdb hnb) hT
  subst hκ
  have hAint : ∀ x : D.Generator, A x 0 = (C.level x : ℚ) := fun x => by
    obtain ⟨n, hn⟩ := exists_int_eq_of_symmetric h₀ e₀ hlev hint hδ hT x
    rw [hlev, hn, Int.floor_intCast]
  have hD : constantPart (minusDifferential (range ∘ D.lower) (range ∘ D.upper)
      (fun _ : Fin 1 => D.w i₀) J) = C.d := by
    rw [show C.d = D.hatDifferential J from rfl, hatDifferential_eq_one i₀]
    exact constantPart_minusDifferential_eq hM
  rw [isLeastLevel_iff_constantPart, hD, isHatTau_iff_of_tildeComplex hG eC, sub_zero]
  simp only [_root_.FilteredComplex.inducedFiltration_ne_bot_iff, hAint, Int.cast_le]
  rfl

end FloerAnalysis.Grid
