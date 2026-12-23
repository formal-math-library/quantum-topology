/-
The Turaev–Viro invariants of the exterior of the figure-eight knot.
-/
import Canon.Bridge.Proofs.TuraevViro.ExteriorDouble
import Canon.Bridge.Proofs.TuraevViro.FigureEightBracket
import Canon.Bridge.Proofs.TuraevViro.FigureEightRTValue
import Canon.Bridge.Proofs.TuraevViro.KnotLevelThree
import Canon.Bridge.Proofs.TuraevViro.OfOther
import Canon.Bridge.Proofs.TuraevViro.Transport
import Canon.Lemmas.Knot.TubeUnique
import Canon.Lemmas.Knot.TubeExteriorMap

/-!
# The values of the invariants of the exterior of the figure-eight knot

For a knot of the 3-sphere isotopic to the figure-eight knot every exterior has a partially ideal
triangulation, and at `A = exp (πi/r)`, `r` odd, the Turaev–Viro invariant of every triangulation
is one positive real number, of exponential growth rate `6 Λ(π/3)`. That this rate is the volume of
the complement is proved in `Canon.Bridge.Proofs.TuraevViro.FigureEightExterior`, apart, since it
needs the hyperbolic structure of the complement.

The double of the exterior is the zero surgery on the knot summed with its mirror image. Its
diagram has vanishing signature, and its value is a positive multiple of a sum of squares of the
values of the coloured Jones polynomials of the knot.

## Main results

* `Knot.so3RTValue_figureEight_mirror_sum`: the value of the zero surgery.
* `Knot.Tube.nonempty_gluedTetrahedra_figureEight`
* `Knot.exists_invariant_figureEight_lobachevsky`: the values and their growth.
-/

noncomputable section

open Filter
open scoped Manifold Real Topology

namespace Knot

open Canon Canon.FigureEight Real LaurentPolynomial Finset in
/-- **The value of the zero surgery on the figure-eight knot summed with its mirror image.**  At
level `r = 2m + 1` and `A = exp (πi / r)` it is `4 sin² (2π/r) / r` times the sum over
`1 ≤ i ≤ m` of the squares of the values of the coloured Jones polynomials of the figure-eight
knot. -/
theorem so3RTValue_figureEight_mirror_sum {K : Canon.Knot} {F : Canon.SpatialFramedLink}
    {D : Canon.LinkDiagram}
    (hK : Canon.Knot.IsConnectedSum figureEight.toPeriodOneKnot
      ⟨figureEight.toPeriodOneKnot.1.mirror, figureEight.toPeriodOneKnot.2⟩ K)
    (hF : F.toLink = K.1) (hf : ∀ i, F.framingNumber i = 0) (hD : D.RepresentsFramed F)
    {m : ℕ} (hm : 1 ≤ m) {a : ℂˣ}
    (ha : (a : ℂ) = Complex.exp (π * Complex.I / (2 * m + 1 : ℕ))) :
    D.so3RTValue (2 * m + 1) a =
      (((4 * Real.sin (2 * π / (2 * m + 1 : ℕ)) ^ 2 / (2 * m + 1 : ℕ)) *
        ∑ i ∈ Icc 1 m,
          (Real.sin (i * (2 * π / (2 * m + 1 : ℕ))) / Real.sin (2 * π / (2 * m + 1 : ℕ)) *
            VolumeConjecture.figureEightSum (2 * i / (2 * m + 1 : ℕ)) i) ^ 2 : ℝ) : ℂ) := by
  classical
  set r := 2 * m + 1 with hr
  obtain ⟨κ, hκ⟩ := hD.exists_selfWrithe_eq
  have hone : F.numComponents = 1 := (congrArg Canon.Link.numComponents hF).trans K.2
  let e : D.Component ≃ Fin 1 := κ.trans (finCongr hone)
  have : Unique D.Component := e.unique
  have hnum : D.numComponents = 1 := by
    rw [← Canon.LinkDiagram.card_component]; simp
  have hw : D.writhe = 0 := by
    have : Subsingleton (Fin F.toLink.numComponents) := (finCongr hone).injective.subsingleton
    have h0 : F.toLink.totalLinkingNumber = 0 :=
      Finset.sum_eq_zero fun p _ => absurd (Subsingleton.elim p.1.1 p.1.2) p.2.ne
    simp [hD.writhe_eq, hf, h0]
  have hlk : F.linkingMatrix = 0 := by
    ext i j
    obtain rfl : i = j := (finCongr hone).injective (Subsingleton.elim _ _)
    simp [Canon.SpatialFramedLink.linkingMatrix, hf]
  have hsig : D.positiveIndex = 0 ∧ D.negativeIndex = 0 := by
    obtain ⟨hp, hn⟩ := hD.indices_eq_inertia
    rw [hp, hn, hlk]
    have h0 : Canon.IntegralForm.realForm
      (0 : Matrix (Fin F.numComponents) (Fin F.numComponents) ℤ)
        = 0 := by
      ext x
      simp [Canon.IntegralForm.realForm, Matrix.toQuadraticForm']
    have hz : sigPos (0 : QuadraticForm ℝ (Fin F.numComponents → ℝ)) = 0 := by
      have := QuadraticForm.sigPos_add_finrank_le_of_nonpos
        (Q := (0 : QuadraticForm ℝ (Fin F.numComponents → ℝ)))
        (V := ⊤) fun x _ => le_of_eq rfl
      rw [finrank_top] at this
      omega
    exact ⟨by rw [h0, hz], by rw [h0, sigNeg, neg_zero, hz]⟩
  have hD' : D.Represents K.1 := hF ▸ hD.represents
  have hbr : D.evenKirbyBracket r =
      ∑ c : Fin m, (bracketQInt ((2 * c + 1 : ℕ) : ℤ) * reducedSum (2 * c + 1)) ^ 2 := by
    rw [Canon.LinkDiagram.evenKirbyBracket, ← Fintype.sum_congr _ _ fun c : Fin m =>
      unknotColourValue_mul_coloredBracket_mirror_sum hK hD' hw c]
    refine Fintype.sum_equiv ((Equiv.funUnique D.Component (Fin ((r - 1) / 2))).trans
      (finCongr (show (r - 1) / 2 = m by omega))) _ _ fun c => ?_
    have hc : (fun i => 2 * ((c i : ℕ) : ℤ)) = fun _ => 2 * ((c default : ℕ) : ℤ) :=
      funext fun i => by rw [Subsingleton.elim i default]
    rw [Fintype.prod_unique, hc]
    rfl
  set g : ℕ → ℝ := fun n =>
    (Real.sin (n * (2 * π / r)) / Real.sin (2 * π / r) *
      VolumeConjecture.figureEightSum (2 * n / r) n) ^ 2
  have hev : bracketEval a (D.evenKirbyBracket r) =
    ((∑ c : Fin m, g (2 * c + 1) : ℝ) : ℂ) := by
    rw [hbr, map_sum, Complex.ofReal_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [map_pow, map_mul, bracketEval_bracketQInt_of_eq_exp ha (by omega),
      bracketEval_reducedSum ha (by omega)]
    simp only [g]
    push_cast
    ring
  have hsym : ∀ n, 0 < n → n < r → g (r - n) = g n := fun n h h' => sq_colourValue_sub h h'
  have hsum : ∑ c : Fin m, g (2 * c + 1) = ∑ i ∈ Icc 1 m, g i := by
    rw [Fin.sum_univ_eq_sum_range fun c => g (2 * c + 1)]
    refine Finset.sum_bij' (fun c _ => if 2 * c + 1 ≤ m then 2 * c + 1 else r - (2 * c + 1))
      (fun i _ => if Odd i then i / 2 else (r - i) / 2) ?_ ?_ ?_ ?_ ?_
    · intro c hc
      rw [mem_range] at hc
      rw [mem_Icc]
      split <;> omega
    · intro i hi
      rw [mem_Icc] at hi
      rw [mem_range]
      split <;> rename_i h <;> rw [Nat.odd_iff] at h <;> omega
    · intro c hc
      rw [mem_range] at hc
      simp only [Nat.odd_iff]
      split_ifs <;> omega
    · intro i hi
      rw [mem_Icc] at hi
      simp only [Nat.odd_iff]
      split_ifs <;> omega
    · intro c hc
      rw [mem_range] at hc
      split
      · rfl
      · exact (hsym (2 * c + 1) (by omega) (by omega)).symm
  rw [Canon.LinkDiagram.so3RTValue, hnum, hsig.1, hsig.2, hev, hsum,
    Canon.LinkDiagram.so3Eta_of_eq_exp ha]
  simp only [Nat.cast_zero, sub_self, neg_zero, zpow_zero, mul_one]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 1
  rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
  ring

variable {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A knot isotopic to the figure-eight knot has the exteriors of the figure-eight knot. -/
theorem Tube.nonempty_homeomorph_exterior_figureEight (hK : K.IsotopicB figureEight.toSphere)
    (T : Tube K) (T₀ : Tube figureEight.toSphere) : Nonempty (T.exterior ≃ₜ T₀.exterior) := by
  obtain ⟨Φ, hΦ⟩ := hK.exists_mapDiffeo_sphere
  obtain ⟨e⟩ := T.nonempty_homeomorph_exterior_mapDiffeo Φ
  have key : ∀ {L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      L = figureEight.toSphere → ∀ T' : Tube L, Nonempty (T'.exterior ≃ₜ T₀.exterior) := by
    rintro _ rfl T'
    exact T'.nonempty_homeomorph_exterior T₀
  exact ⟨e.trans (key hΦ (T.mapDiffeo Φ)).some⟩

/-- An exterior of a knot isotopic to the figure-eight knot has a partially ideal triangulation. -/
theorem Tube.nonempty_gluedTetrahedra_figureEight (hK : K.IsotopicB figureEight.toSphere)
    (T : Tube K) : Nonempty (TuraevViro.GluedTetrahedra T.exterior) := by
  obtain ⟨T₀, h0, hT, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere
    figureEight.toSphere isOpen_univ (Set.subset_univ _)
  obtain ⟨⟨G⟩, -⟩ := exists_stateSum_figureEight_eq_so3RTValue T₀ h0 hT
  obtain ⟨e⟩ := T.nonempty_homeomorph_exterior_figureEight hK T₀
  exact TuraevViro.GluedTetrahedra.nonempty_of_homeomorph _ (G.homeomorph.trans e.symm)

/-- The invariant at an odd level of every triangulation of every space homeomorphic to an
exterior of a knot isotopic to the figure-eight knot is `figureEightTuraevViro`. -/
theorem Tube.invariant_figureEight (hK : K.IsotopicB figureEight.toSphere) (T : Tube K)
    {M : Type*} [TopologicalSpace M] (e : M ≃ₜ T.exterior) (G : TuraevViro.GluedTetrahedra M)
    {m : ℕ} (hm : 1 ≤ m) {A : ℂˣ}
    (hA : (A : ℂ) = Complex.exp (π * Complex.I / (2 * m + 1 : ℕ))) :
    G.invariant (2 * m + 1) A = (figureEightTuraevViro m : ℂ) := by
  have hr : Odd (2 * m + 1) := odd_two_mul_add_one m
  have hr3 : 3 ≤ 2 * m + 1 := by omega
  have hprim : IsPrimitiveRoot A (2 * (2 * m + 1)) := by
    rw [← IsPrimitiveRoot.coe_units_iff, hA]
    convert Complex.isPrimitiveRoot_exp (2 * (2 * m + 1)) (by omega) using 2
    push_cast
    field_simp
  obtain ⟨T₀, h0, hT, -⟩ := Tube.exists_isZeroFramed_preservesOrientation_sphere
    figureEight.toSphere isOpen_univ (Set.subset_univ _)
  obtain ⟨e₀⟩ := T.nonempty_homeomorph_exterior_figureEight hK T₀
  let f := e.trans e₀
  obtain ⟨cs, hM, o, -⟩ := T₀.exists_orientedAtlas
  have hN : Canon.IsTopologicalManifoldWithBoundary 3 T₀.exterior :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  rw [T₀.invariant_eq_turaevViroSO3 f G hr hr3 hprim,
    G.turaevViroSO3_eq_other_of_homeomorph f hN (by omega) A]
  obtain ⟨-, K', F, hsum, hF, hf, hval⟩ := exists_stateSum_figureEight_eq_so3RTValue T₀ h0 hT
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  rw [hval D hD _ hr3 hr (A ^ 2) A (by
      rw [Units.val_pow_eq_pow_val, hA, ← Complex.exp_nat_mul]
      ring_nf) hA,
    so3RTValue_figureEight_mirror_sum hsum hF hf hD hm hA]
  rfl

/-- **The growth of the invariants of the exterior of the figure-eight knot.** For a knot isotopic
to the figure-eight knot the invariants at odd levels `r` have positive values `v r` common to all
triangulations of all exteriors, and `(2π/r) log v r` tends to `6 Λ(π/3)`. -/
theorem exists_invariant_figureEight_lobachevsky (hK : K.IsotopicB figureEight.toSphere) :
    ∃ v : ℕ → ℝ,
      (∀ (T : Tube K) {M : Type} [TopologicalSpace M], (M ≃ₜ T.exterior) →
        ∀ (G : TuraevViro.GluedTetrahedra M) (r : ℕ), Odd r → 3 ≤ r →
          G.invariant r (Units.mk0 (Complex.exp (π * Complex.I / r)) (Complex.exp_ne_zero _)) =
            (v r : ℂ)) ∧
      (∀ r : ℕ, Odd r → 3 ≤ r → 0 < v r) ∧
      Tendsto (fun r : ℕ => 2 * π / r * Real.log (v r)) (atTop ⊓ 𝓟 {r : ℕ | Odd r})
        (𝓝 (6 * Hyperbolic.lobachevsky (π / 3))) := by
  refine ⟨fun r => figureEightTuraevViro (r / 2), fun T M _ e G r hr hr3 => ?_,
    fun r hr hr3 => figureEightTuraevViro_pos (by omega), ?_⟩
  · obtain ⟨m, rfl⟩ := hr
    simp only [show (2 * m + 1) / 2 = m by omega]
    exact T.invariant_figureEight hK e G (by omega) rfl
  · have hd : Tendsto (fun r : ℕ => r / 2) (atTop ⊓ 𝓟 {r : ℕ | Odd r}) atTop :=
      (Nat.tendsto_div_const_atTop two_ne_zero).mono_left inf_le_left
    refine (tendsto_log_figureEightTuraevViro.comp hd).congr'
      (eventually_inf_principal.2 (Eventually.of_forall fun r hr => ?_))
    obtain ⟨m, rfl⟩ := hr
    simp only [Function.comp_apply, show (2 * m + 1) / 2 = m by omega]

end Knot

end
