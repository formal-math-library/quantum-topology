/-
The normalised gradings of the link complex of a doubly pointed diagram exist.
-/
import Canon.Lemmas.FloerAnalysis.Grid.BigradedSymmetry
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.FloerAnalysis.Grid.MinusTopClass
import Canon.Lemmas.FloerAnalysis.Grid.OneBasepoint

/-!
# Existence of normalised gradings

Let a doubly pointed diagram have a copy `C` of its hat complex whose tensor product with a power
of `V` is, after shifts, the tilde complex of a grid diagram of a knot, and let the cycles of `C`
of non-zero degree bound.  Then the Maslov grading of `C` needs no shift, the level shifted by
the shift of the tilde complex is symmetric, and the two are gradings of the link complex in the
normalised sense: the homology of `∂⁻` has its top class in degree zero and the hat homology is
symmetric.

## Main results

* `FloerAnalysis.Grid.exists_preimage_mem_grading`: homogeneous preimages of homogeneous
  boundaries.
* `FloerAnalysis.Grid.exists_isGrading_of_tildeComplex`: existence.
-/

open Set HeegaardFloer GridConcordance
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Grid

/-- A boundary of degree `d` is the boundary of a chain of degree `d + 1`. -/
theorem exists_preimage_mem_grading (C : GridConcordance.FilteredComplex) {d : ℤ}
    {b : C.Generator →₀ ZMod 2} (hb : b ∈ C.grading d) (hr : b ∈ LinearMap.range C.d) :
    ∃ a ∈ C.grading (d + 1), C.d a = b := by
  classical
  obtain ⟨u, hu⟩ := hr
  set a : C.Generator →₀ ZMod 2 := u.filter fun x => C.maslov x = d + 1
  set r : C.Generator →₀ ZMod 2 := u.filter fun x => ¬ C.maslov x = d + 1
  have ha : a ∈ C.grading (d + 1) := (Finsupp.mem_supported _ _).2 fun x hx => by
    rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hx
    exact hx.2
  have hr' : r ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | C.maslov x ≠ d + 1} :=
    (Finsupp.mem_supported _ _).2 fun x hx => by
      rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hx
      exact hx.2
  have hdr : C.d r ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | C.maslov x ≠ d} := by
    clear_value r
    rw [Finsupp.supported_eq_span_single] at hr'
    induction hr' using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨x, hx, rfl⟩ := hv
      refine (Finsupp.mem_supported _ _).2 fun y hy => ?_
      have := C.maslov_of_mem_support x y hy
      change C.maslov x ≠ d + 1 at hx
      change C.maslov y ≠ d
      omega
    | zero => simp
    | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw
    | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ c hv
  refine ⟨a, ha, ?_⟩
  have hsplit : C.d a + C.d r = b := by
    rw [← map_add, Finsupp.filter_add_filter_not, hu]
  have hda : C.d a ∈ C.grading d := C.gradedFiltered.d_mem_grade_of_succ ha
  suffices C.d r = 0 by rwa [this, add_zero] at hsplit
  have h1 : C.d r ∈ C.grading d := by
    rw [← eq_sub_iff_add_eq'] at hsplit
    rw [hsplit]
    exact sub_mem hb hda
  refine Finsupp.ext fun x => by_contra fun hx => ?_
  exact (Finsupp.mem_supported _ _).1 hdr (Finsupp.mem_support_iff.2 hx)
    ((Finsupp.mem_supported _ _).1 h1 (Finsupp.mem_support_iff.2 hx))

section Transport

variable {C : GridConcordance.FilteredComplex} {G : Type*} {e : C.Generator ≃ G}
  {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
  (hδ : ∀ x y, δ (Finsupp.single (e x) 1) (e y) = C.d (Finsupp.single x 1) y)
  {M : G → ℤ} {c : ℤ} (hM : ∀ x, M (e x) = C.maslov x + c)

include hδ in
/-- A bijection of the generators that keeps the entries carries the differential along. -/
theorem map_domLCongr (v : C.Generator →₀ ZMod 2) :
    δ (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e v) =
      Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e (C.d v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw]
  | single x a =>
    rw [← Finsupp.smul_single_one]
    simp only [map_smul]
    refine congrArg _ (Finsupp.ext fun q => ?_)
    obtain ⟨y, rfl⟩ := e.surjective q
    rw [Finsupp.domLCongr_single, hδ]
    simp

include hM in
/-- The chains of degree `d` go to chains of degree `d + c`. -/
theorem domLCongr_mem_supported {d : ℤ} {v : C.Generator →₀ ZMod 2} (hv : v ∈ C.grading d) :
    Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e v ∈
      Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = d + c} := by
  refine (Finsupp.mem_supported _ _).2 fun q hq => ?_
  obtain ⟨y, rfl⟩ := e.surjective q
  have hy : v y ≠ 0 := by simpa using Finsupp.mem_support_iff.1 hq
  change M (e y) = d + c
  rw [hM]
  exact congrArg (· + c) ((Finsupp.mem_supported _ _).1 hv (Finsupp.mem_support_iff.2 hy))

include hδ hM in
/-- Cycles of the degrees in which those of `C` bound are boundaries of chains one degree
higher. -/
theorem exists_preimage_mem_supported
    (hdeg : ∀ d : ℤ, d ≠ 0 → ∀ v ∈ C.grading d, C.d v = 0 → v ∈ LinearMap.range C.d)
    {d : ℤ} (hd : d ≠ c) {b : G →₀ ZMod 2}
    (hb : b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = d}) (hdb : δ b = 0) :
    ∃ a ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = d + 1}, δ a = b := by
  set g := Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e with hg
  have hbG : g.symm b ∈ C.grading (d - c) := by
    refine (Finsupp.mem_supported _ _).2 fun x hx => ?_
    have h : b (e x) ≠ 0 := by simpa [hg] using Finsupp.mem_support_iff.1 hx
    have h2 : M (e x) = d := (Finsupp.mem_supported _ _).1 hb (Finsupp.mem_support_iff.2 h)
    rw [hM] at h2
    change C.maslov x = d - c
    omega
  have hcyc : C.d (g.symm b) = 0 := g.injective (by
    rw [← map_domLCongr hδ, ← hg, g.apply_symm_apply, hdb, map_zero])
  obtain ⟨a, ha, hda⟩ :=
    exists_preimage_mem_grading C hbG (hdeg (d - c) (sub_ne_zero.2 hd) _ hbG hcyc)
  refine ⟨g a, ?_, by rw [map_domLCongr hδ, ← hg, hda, g.apply_symm_apply]⟩
  have h := domLCongr_mem_supported hM ha
  rwa [show d - c + 1 + c = d + 1 by ring] at h

include hδ in
/-- What is no boundary goes to what is no boundary. -/
theorem domLCongr_notMem_range {v : C.Generator →₀ ZMod 2} (hv : v ∉ LinearMap.range C.d) :
    Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e v ∉ LinearMap.range δ := by
  rintro ⟨u, hu⟩
  refine hv ⟨(Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e).symm u,
    (Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e).injective ?_⟩
  rw [← map_domLCongr hδ, LinearEquiv.apply_symm_apply, hu]

end Transport

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A complex of which a hat complex of a knot is a shift by a change of levels has a cycle of
degree zero that does not bound. -/
theorem exists_cycle_of_equivalent_shiftComplex {C₀ C : GridConcordance.FilteredComplex}
    (h₀ : IsHatKnotComplex K C₀) {κ : ℤ} (h : C₀.Equivalent (shiftComplex C 0 κ)) :
    ∃ v ∈ C.grading 0, C.d v = 0 ∧ v ∉ LinearMap.range C.d := by
  obtain ⟨c, hc, hdc, hnc⟩ := exists_cycle_grading_zero h₀
  obtain ⟨-, -, f, f', k, k', f1, -, -, -, -, -, -, -, fd, gd, r, -⟩ := h
  refine ⟨f c, (Finsupp.mem_supported _ _).2 fun x hx => ?_,
    ((LinearMap.congr_fun fd c).symm.trans (congrArg f hdc)).trans (map_zero f), ?_⟩
  · have h : C.maslov x + 0 = 0 := (Finsupp.mem_supported _ _).1 (f1 0 c hc) hx
    change C.maslov x = 0
    omega
  · rintro ⟨u, hu⟩
    refine hnc ⟨f' u - k c, ?_⟩
    have h1 := LinearMap.congr_fun r c
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      hdc, map_zero, add_zero] at h1
    have h2 : C₀.d (f' u) = f' (C.d u) := (LinearMap.congr_fun gd u).symm
    rw [map_sub, h2, hu, h1]
    abel

variable {D : PointedDiagram} [Subsingleton (Fin D.k)] (i₀ : Fin D.k)
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

/-- **Normalised gradings exist**, for a diagram whose hat complex, tensored with a power of `V`,
is up to shifts the tilde complex of a grid diagram of a knot. -/
theorem exists_isGrading_of_tildeComplex {m : ℕ} {G : _root_.Grid.Diagram (m + 1)}
    (hG : G.Presents K) {p : D.Surface} {C : GridConcordance.FilteredComplex}
    (hC : IsHatComplex D J {p} C)
    (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hdeg : ∀ d : ℤ, d ≠ 0 → ∀ c ∈ C.grading d, C.d c = 0 → c ∈ LinearMap.range C.d) {μ κ : ℤ}
    (hequiv : (tildeComplex G).Equivalent (shiftComplex (C.tensor (wPower m)) μ κ))
    (hsq : ∀ x : D.Generator, ∃ a : ZMod 2,
      minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J
        (minusDifferential (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) J
          (Finsupp.single x 1)) =
        Finsupp.single x (MvPolynomial.C a * MvPolynomial.X 0)) :
    ∃ (M : D.Generator → ℤ) (A : D.Generator → Fin 1 → ℚ),
      IsGrading (range ∘ D.lower) (range ∘ D.upper) (fun _ : Fin 1 => D.w i₀) (fun _ : Fin 1 => p)
        J id M A := by
  classical
  obtain ⟨e, hm, hl, hd⟩ := hC
  have : Finite C.Generator := C.finite_generator
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := Finite.of_equiv _ e
  obtain ⟨hMrel, hArel⟩ := relative_gradings_of_isHatComplex i₀ e hm hl
  set M : D.Generator → ℤ := fun x => C.maslov (e.symm x)
  set A : D.Generator → Fin 1 → ℚ := fun x _ => (C.level (e.symm x) : ℚ) + κ
  have hA : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : SymmetricProductSpace D.Surface D.d) y) (j : Fin 1) (nw nz : Fin 1 → ℤ),
      (∀ i, id i = j → HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) ((fun _ : Fin 1 => D.w i₀) i) φ (nw i)) →
      (∀ i, id i = j → HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) ((fun _ : Fin 1 => p) i) φ (nz i)) →
      A x j - A y j = alexanderDifference id nw nz j := fun x y φ j nw nz hw hz => by
    rw [← hArel x y φ j nw nz hw hz]
    exact add_sub_add_right_eq_sub _ _ _
  -- the hat differential is that of the copy
  set dhat : (D.Generator →₀ ZMod 2) →ₗ[ZMod 2] (D.Generator →₀ ZMod 2) := D.hatDifferential J
  have hentry : ∀ x y, dhat (Finsupp.single (e x) 1) (e y) = C.d (Finsupp.single x 1) y :=
    fun x y => (hd x y).symm
  have hM₀ : ∀ x, M (e x) = C.maslov x + 0 := fun x => by simp [M]
  have hpos : ∀ d : ℤ, 0 < d → ∀ b ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = d},
      dhat b = 0 → ∃ a ∈ Finsupp.supported (ZMod 2) (ZMod 2) {x | M x = d + 1}, dhat a = b :=
    fun d hd0 b hb hdb => exists_preimage_mem_supported hentry hM₀ hdeg hd0.ne' hb hdb
  -- the class in degree zero
  obtain ⟨C₀, h₀⟩ := exists_isHatKnotComplex hG
  have e₀ := equivalent_shiftComplex_of_tildeComplex hG h₀ hequiv
  obtain rfl := eq_zero_of_isHatKnotComplex_shift h₀ hdeg e₀
  obtain ⟨v₀, hv₀, hdv₀, hnv₀⟩ := exists_cycle_of_equivalent_shiftComplex h₀ e₀
  -- the square of the minus differential
  obtain ⟨P, _, hsqP⟩ := exists_sq_eq_of_single (G := D.Generator) hsq
  have hdeg' := minusDifferential_single_mem (J := J) hMrel
  have hconst : ∀ v, constantTerms (minusDifferential (range ∘ D.lower) (range ∘ D.upper)
      (fun _ : Fin 1 => D.w i₀) J v) = dhat (constantTerms v) := fun v => by
    rw [← constantPart_constantTerms, constantPart_minusDifferential_eq hMrel]
    exact LinearMap.congr_fun (hatDifferential_eq_one i₀).symm _
  refine ⟨M, A, hMrel, hA, ?_, fun d hd0 v hv hdv => ?_, ?_⟩
  · exact exists_top_class (G := D.Generator) (p := P) hsqP hdeg' hconst hpos
      (by simpa only [add_zero] using domLCongr_mem_supported hM₀ hv₀)
      ((map_domLCongr hentry _).trans (by rw [hdv₀, map_zero]))
      (domLCongr_notMem_range hentry hnv₀)
  · obtain ⟨a, -, ha⟩ :=
      exists_preimage_of_pos (G := D.Generator) (p := P) hsqP hdeg' hconst hpos hd0 hv hdv
    exact ⟨a, ha⟩
  · refine (finsum_finrank_bigradedHomology_eq_reflection_iff (shiftComplex C 0 κ) e
      (fun (x : C.Generator) => ?_) (fun (x y : C.Generator) => ?_) fun (x : C.Generator) => ?_).2
        (levelRank_shift_neg hG hequiv)
    · change C.maslov (e.symm (e x)) = C.maslov x + 0
      rw [e.symm_apply_apply, add_zero]
    · refine (hatFloerDifferential_wz_apply hA hp (e x) (e y)).trans ?_
      refine if_congr ?_ ((DFunLike.congr_fun (LinearMap.congr_fun
        (hatDifferential_eq_one i₀).symm _) _).trans (hentry x y)) rfl
      change _ ↔ C.level x + κ = C.level y + κ
      simp only [A, e.symm_apply_apply, add_left_inj, Int.cast_inj]
    · change (C.level (e.symm (e x)) : ℚ) + κ = ((C.level x + κ : ℤ) : ℚ)
      rw [e.symm_apply_apply]
      push_cast
      rfl

end FloerAnalysis.Grid
