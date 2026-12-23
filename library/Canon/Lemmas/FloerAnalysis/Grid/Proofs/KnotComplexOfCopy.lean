/-
A normalised copy of the hat complex makes up the knot-filtered complex of the diagram.
-/
import Canon.GridConcordance.HolomorphicHatComplex
import Canon.Lemmas.FloerAnalysis.Grid.GradingExists
import Canon.Lemmas.GridConcordance.EulerCharacteristic.Model
import Canon.Lemmas.GridConcordance.Hat.ModelConsequences

/-!
# The knot-filtered complex from a normalised copy of the hat complex

Let a diagram with one pair of basepoints of a knot have, for a path with finite and transversal
moduli spaces, a copy of its hat complex which is a hat complex of the knot as read on grid
diagrams.  Then the gradings of the copy, with the minus differential, make up the knot-filtered
complex of the diagram, and the copy is its hat complex.

## Main results

* `FloerAnalysis.Grid.isHatKnotComplex_of_equivalent`: hat complexes of a knot up to equivalence.
* `FloerAnalysis.Grid.isSphereHomology_of_isHatKnotComplex`: the homology of the three-sphere.
* `FloerAnalysis.Grid.isHolomorphicHatComplex_of_isHatKnotComplex`: the knot-filtered complex.
-/

open Set HeegaardFloer GridConcordance
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Grid

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A complex equivalent to a hat complex of a knot is one. -/
theorem isHatKnotComplex_of_equivalent {C C' : GridConcordance.FilteredComplex}
    (h : IsHatKnotComplex K C) (e : C.Equivalent C') : IsHatKnotComplex K C' :=
  ⟨h.1, fun n G hG i => (h.2 n G hG i).trans e⟩

/-- A hat complex of a knot is one of every isotopic knot. -/
theorem isHatKnotComplex_of_isotopic
    {K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {C : GridConcordance.FilteredComplex} (h : IsHatKnotComplex K C) (hK : K.IsotopicB K') :
    IsHatKnotComplex K' C := by
  obtain ⟨n, G, hG⟩ := h.1
  exact ⟨⟨n, G, hG.of_isotopic hK⟩, fun n G hG i => h.2 n G (hG.of_isotopic hK.symm) i⟩

/-- A hat complex of a knot carries the homology of the three-sphere: one class in degree zero,
and every cycle is a boundary or differs from it by one. -/
theorem isSphereHomology_of_isHatKnotComplex {G : Type*} {C : GridConcordance.FilteredComplex}
    (h : IsHatKnotComplex K C) (e : C.Generator ≃ G) {δ : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)}
    (hδ : ∀ x y, δ (Finsupp.single (e x) 1) (e y) = C.d (Finsupp.single x 1) y) :
    IsKnotFilteredComplex.IsSphereHomology δ fun x => C.maslov (e.symm x) := by
  obtain ⟨c, hc, hdc, hnc⟩ := exists_cycle_grading_zero h
  have hcomm := map_domLCongr hδ
  set g := Finsupp.domLCongr (M := ZMod 2) (R := ZMod 2) e with hg
  refine ⟨g c, ?_, by rw [hcomm, hdc, map_zero], domLCongr_notMem_range hδ hnc, fun c' hc' => ?_⟩
  · exact domLCongr_mem_supported (e := e) (M := fun x => C.maslov (e.symm x)) (c := 0)
      (fun x => by simp) hc
  -- the cycles are the boundaries and the line of `c`
  have hrange : LinearMap.range C.d ≤ LinearMap.ker C.d :=
    LinearMap.range_le_ker_iff.2 C.d_comp_d
  set W := LinearMap.range C.d ⊔ Submodule.span (ZMod 2) {c}
  have hle : W ≤ LinearMap.ker C.d :=
    sup_le hrange ((Submodule.span_singleton_le_iff_mem _ _).2 hdc)
  have hlt : LinearMap.range C.d < W := lt_of_le_of_ne le_sup_left fun heq => hnc (by
    rw [heq]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self c))
  have hW : W = LinearMap.ker C.d := Submodule.eq_of_le_of_finrank_le hle (by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    have := h.finrank_ker_d
    omega)
  have hv : g.symm c' ∈ W := by
    rw [hW, LinearMap.mem_ker]
    refine g.injective ?_
    rw [← hcomm, g.apply_symm_apply, hc', map_zero]
  obtain ⟨b, hb, s, hs, hbs⟩ := Submodule.mem_sup.1 hv
  obtain ⟨u, rfl⟩ := hb
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hs
  have hmem : δ (g u) = g (C.d u) := hcomm u
  obtain rfl | rfl : r = 0 ∨ r = 1 := (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) r
  · refine Or.inl ⟨g u, ?_⟩
    rw [hmem, ← g.apply_symm_apply c', ← hbs, zero_smul, add_zero]
  · refine Or.inr ⟨g u, ?_⟩
    rw [hmem, ← g.apply_symm_apply c', ← hbs, one_smul, map_add, add_sub_cancel_right]

variable {D : PointedDiagram} [Subsingleton (Fin D.k)] (i₀ : Fin D.k)
  {J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}

omit [Subsingleton (Fin D.k)] in
/-- The hat differential of the knot-filtered complex counts as that of the hat complex: for a
class between generators the index and the multiplicity are unique. -/
theorem knotHatDifferential_eq :
    IsKnotFilteredComplex.hatDifferential SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) (D.w i₀) J =
    hatFloerDifferential SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      (fun _ : Fin 1 => D.w i₀) (fun _ : Fin 1 => D.w i₀) J := by
  unfold IsKnotFilteredComplex.hatDifferential hatFloerDifferential
  refine congrArg _ (funext fun x => finsum_congr fun y => congrArg _ ?_)
  refine HatDifferential.diskCount_congr fun φ h1 => ?_
  obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves (D.w_notMem i₀)
  refine ⟨fun h0 => ⟨fun μ hμ => ?_, fun _ => ⟨fun n => ?_, fun n => ?_⟩⟩,
    fun h => ((h.2 0).1 0).2 rfl⟩
  · exact (DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses φ).unique hμ h1
  all_goals exact ⟨fun hn => DiagramClasses.hasClassMultiplicity_unique hwa hwb hn h0,
    fun hn => hn ▸ h0⟩

/-- **The knot-filtered complex.**  A copy of the hat complex that is a hat complex of the knot is
the hat complex of the knot-filtered complex of the diagram, for a path with finite and
transversal moduli spaces. -/
theorem isHolomorphicHatComplex_of_isHatKnotComplex {p : D.Surface}
    {C : GridConcordance.FilteredComplex} (hC : IsHatComplex D J {p} C)
    (h : IsHatKnotComplex K C)
    (hdiag : IsKnotFilteredComplex.IsDiagramOf (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) p K)
    (hfin : IsKnotFilteredComplex.HasFiniteModuli SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J)
    (htr : IsKnotFilteredComplex.HasTransverseModuli SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) J) :
    IsHolomorphicHatComplex (range ∘ D.lower) (range ∘ D.upper) (D.w i₀) p J K C := by
  classical
  obtain ⟨e, hm, hl, hd⟩ := hC
  have : Finite ↥(torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) := D.finite_generator
  obtain ⟨hM, hA⟩ := relative_gradings_of_isHatComplex i₀ e hm hl
  have hentry : ∀ x y, D.hatDifferential J (Finsupp.single (e x) 1) (e y) =
      C.d (Finsupp.single x 1) y := fun x y => (hd x y).symm
  have heuler : IsKnotFilteredComplex.eulerSum (fun x => C.maslov (e.symm x))
      (fun x => C.level (e.symm x)) = C.eulerCharacteristic :=
    finsum_comp_equiv e.symm (f := fun x => ((C.maslov x).negOnePow : ℤ) •
      (LaurentPolynomial.T (C.level x) : LaurentPolynomial ℤ))
  refine ⟨fun x => C.maslov (e.symm x), fun x => C.level (e.symm x), _, _, _,
    { diagram := hdiag
      differential_eq := rfl
      finite_moduli := hfin
      transverse := htr
      relative := ⟨fun x y φ μ n hμ hn => ?_, fun x y φ nw nz hw hz => ?_⟩
      hat_homology := ?_
      euler := heuler ▸ h.isNormalizedAlexanderPolynomial
      piece_eq := fun _ => rfl
      level_eq := fun _ => rfl }, e, fun x => ?_, fun x => ?_, fun x y => ?_⟩
  · simpa [maslovDifference] using hM x y φ μ (fun _ => n) hμ fun _ => hn
  · have := hA x y φ 0 (fun _ => nw) (fun _ => nz) (fun _ _ => hw) (fun _ _ => hz)
    simp [alexanderDifference, Finset.filter_true_of_mem, Fin.eq_zero] at this
    exact_mod_cast this
  · rw [knotHatDifferential_eq, ← hatDifferential_eq_one]
    exact isSphereHomology_of_isHatKnotComplex h e hentry
  · simp
  · simp
  · rw [← hentry x y, hatDifferential_eq_one i₀, ← constantPart_minusDifferential_eq hM,
      constantPart_single]
    rfl

end FloerAnalysis.Grid

end
