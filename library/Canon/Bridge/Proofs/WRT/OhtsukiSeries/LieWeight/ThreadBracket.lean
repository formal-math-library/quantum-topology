/-
Threaded brackets in the variable `ħ` and the coloured brackets of a diagram.
-/
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.EvenColours
import Canon.Bridge.Proofs.WRT.OhtsukiSeries.IntegrandEval
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.Surgery.CorrespondingMatrix
import Canon.Other.Proofs.Lemmas.Knot.TwistedUnknotDiagram
import Canon.Other.Proofs.Lemmas.Knot.Unknot.FramedType
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSmall
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbyJonesBracket
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpectatorFraming
import Canon.Other.Proofs.Lemmas.Skein.Slide.FramingChange

/-!
# Threaded brackets at `A = exp (ħ / 16)`

The bracket at `A = exp (ħ / 16)` of a framed link threaded by Chebyshev polynomials of even
degree is the coloured bracket of a diagram of the link with some framings, in the variable
`A = exp (ħ / 4)` with `ħ` scaled by `1 / 4`, times the twists to the change of the framings.

## Main results

* `OhtsukiGauss.threadValue_chebyshev_even`
* `OhtsukiGauss.exists_diagram_evenColour_expansion`
* `OhtsukiGauss.threadValue_chebyshev_unknot`
-/

noncomputable section

open Finset LaurentPolynomial Canon Canon.KnotPolynomial Canon.Skein.SpaceBracket
open scoped Manifold

namespace OhtsukiGauss

/-- Evaluation at a unit `exp (ħ / 16)` is the substitution `exp (ħ / 4)` with `ħ` scaled. -/
theorem evalAt_eq_rescale_expSubst (A : (PowerSeries ℂ)ˣ)
    (hA : (A : PowerSeries ℂ) = PowerSeries.rescale (1 / 16 : ℂ) (PowerSeries.exp ℂ))
    (p : ℤ[T;T⁻¹]) :
    evalAt A p = PowerSeries.rescale (1 / 4 : ℂ)
      (PowerSeries.map (algebraMap ℚ ℂ) (expSubst (1 / 4) p)) := by
  have hu : A = Units.map ((PowerSeries.rescale (1 / 4 : ℂ)).comp
      (PowerSeries.map (algebraMap ℚ ℂ))).toMonoidHom (expUnit (1 / 4)) := by
    refine Units.ext ?_
    rw [hA]
    simp only [expUnit, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      RingHom.comp_apply]
    rw [← PowerSeries.rescale_map, PowerSeries.map_exp, PowerSeries.rescale_rescale]
    norm_num
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n b =>
    rw [map_mul, map_mul, map_mul, map_mul]
    congr 1
    · simp [evalAt, expSubst]
    · rw [evalAt, eval₂_T, expSubst, eval₂_T, hu, ← map_zpow]
      rfl

/-- The power of the unit is the exponential. -/
theorem evalAt_T_eq (A : (PowerSeries ℂ)ˣ)
    (hA : (A : PowerSeries ℂ) = PowerSeries.rescale (1 / 16 : ℂ) (PowerSeries.exp ℂ)) (k : ℤ) :
    evalAt A (T k) = PowerSeries.rescale ((k : ℂ) / 16) (PowerSeries.exp ℂ) := by
  rw [evalAt_eq_rescale_expSubst A hA, expSubst_T]
  simp only [expUnit]
  rw [← PowerSeries.rescale_map, PowerSeries.map_exp, PowerSeries.rescale_rescale]
  congr 2
  simp
  ring

/-- The threaded bracket of a framed link in even colours, from a diagram of the same link with
other framings. -/
theorem threadValue_chebyshev_even {K : Canon.Link}
    {v v₀ : Fin K.numComponents → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ i, IsFraming (K.curve i) (v i)) (hv₀ : ∀ i, IsFraming (K.curve i) (v₀ i))
    {D : LinkDiagram} (κ : D.Component ≃ Fin K.numComponents)
    (hD : ∀ m : Fin K.numComponents → ℤ,
      evalAt (isUnit_T (R := ℤ) 1).unit (D.coloredBracket (m ∘ κ)) =
        threadValue (isUnit_T (R := ℤ) 1).unit (⟨K, v₀, hv₀⟩ : SpatialFramedLink).toFramedLink
          fun i : Fin K.numComponents => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (m i))
    (A : (PowerSeries ℂ)ˣ)
    (hA : (A : PowerSeries ℂ) = PowerSeries.rescale (1 / 16 : ℂ) (PowerSeries.exp ℂ))
    (N : Fin K.numComponents → ℕ) (hN : ∀ i, Even (N i)) :
    threadValue A (⟨K, v, hv⟩ : SpatialFramedLink).toFramedLink
        (fun i : Fin K.numComponents => Polynomial.Chebyshev.S (PowerSeries ℂ) (N i : ℤ)) =
      (∏ i, PowerSeries.rescale
          ((((⟨K, v, hv⟩ : SpatialFramedLink).framingNumber i : ℂ) -
              ((⟨K, v₀, hv₀⟩ : SpatialFramedLink).framingNumber i : ℂ)) *
            ((N i : ℂ) * ((N i : ℂ) + 2)) / 16) (PowerSeries.exp ℂ)) *
        PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.map (algebraMap ℚ ℂ)
          (expSubst (1 / 4) (D.coloredBracket fun x => (N (κ x) : ℤ)))) := by
  set V : ℤ[T;T⁻¹]ˣ := (isUnit_T (R := ℤ) 1).unit with hV
  have hAV : Units.map (evalAt A : ℤ[T;T⁻¹] →* PowerSeries ℂ) V = A :=
    Units.ext (by simp [evalAt, hV])
  have e : ∀ (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (k : Fin L.numComponents → ℤ),
      threadValue A L (fun j => Polynomial.Chebyshev.S (PowerSeries ℂ) (k j)) =
        evalAt A (threadValue V L fun j => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (k j)) :=
    fun L k => by rw [← threadValue_map, hAV]; simp [Polynomial.Chebyshev.map_S]
  refine (e _ _).trans ((congrArg (evalAt A)
    (threadValue_colour_of_framing K hv₀ hv fun i => (N i : ℤ))).trans ?_)
  rw [map_mul, map_prod]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) ?_
  · have h1 : ((-1 : ℤ[T;T⁻¹]ˣ) ^ (N i : ℤ)) = 1 := by
      obtain ⟨k, hk⟩ := hN i
      rw [hk, zpow_natCast, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [h1, one_mul, ← zpow_mul, T_unit_zpow, evalAt_T_eq A hA]
    congr 2
    push_cast
    ring
  · refine (congrArg (evalAt A) ((hD _).symm.trans (evalAt_variable _))).trans ?_
    exact evalAt_eq_rescale_expSubst A hA _

/-- An integer framed link with diagonal linking matrix has, for every framings in space with
its framing numbers, a diagram whose coloured brackets are its threaded brackets and have
Habiro's expansion. -/
theorem exists_diagram_evenColour_expansion {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m) {g : Fin m → ℤ}
    (hg : L.toSphere.toLink.linkingMatrix L.framing = Matrix.diagonal g)
    {v : Fin m → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ i, IsFraming (L.toLink.toPeriodOne.curve i) (v i))
    (hf : ∀ i, (⟨L.toLink.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber i =
      L.framing i) :
    ∃ (D : LinkDiagram) (κ : D.Component ≃ Fin m) (c : (D.Component → ℕ) → ℤ[T;T⁻¹]),
      D.RepresentsFramed (⟨L.toLink.toPeriodOne, v, hv⟩ : SpatialFramedLink) ∧
      (∀ n : Fin m → ℤ, evalAt (isUnit_T (R := ℤ) 1).unit (D.coloredBracket (n ∘ κ)) =
        threadValue (isUnit_T (R := ℤ) 1).unit
          (⟨L.toLink.toPeriodOne, v, hv⟩ : SpatialFramedLink).toFramedLink
          fun i : Fin m => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (n i)) ∧
      (∀ p x, qBraceProd (isUnit_T (R := ℤ) 1).unit (2 * p x + 1 : ℕ) (p x) *
        qNat (isUnit_T (R := ℤ) 1).unit (p x + 1) ∣ c p) ∧
      ∀ (N : ℕ) (n : D.Component → ℕ), (∀ x, Even (n x)) → (∀ x, n x < N) →
        ∃ H : ℤ[T;T⁻¹],
          quantumSquare H = ∑ p ∈ Fintype.piFinset fun _ => range N,
            c p * ∏ x, cyclotomicBasis (isUnit_T (R := ℤ) 1).unit (p x) (n x) ∧
          D.coloredBracket (fun x => (n x : ℤ)) =
            T (∑ x, g (κ x) * ((n x : ℤ) * (n x + 2))) * quantumSquare (quantumSquare H) := by
  set F : SpatialFramedLink := ⟨L.toLink.toPeriodOne, v, hv⟩
  have hlk : F.linkingMatrix = Matrix.diagonal g := by
    have h := Knot.IntFramedLink.linkingMatrix_eq_submatrix (F := F) (e := Equiv.refl (Fin m))
      (Knot.Link.ofPeriodOne_toPeriodOne _).symm fun i => (hf i).symm
    rw [hg] at h
    exact h.symm
  obtain ⟨D, hD⟩ := F.exists_representsFramed
  obtain ⟨κ, -, hκ⟩ := hD.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
  obtain ⟨c, hdiv, hexp⟩ := F.exists_evenColour_expansion_of_threadValue g hlk κ hκ
  exact ⟨D, κ, c, hD, hκ, hdiv, hexp⟩

/-- The threaded bracket of an unknot framed `0` in an even colour. -/
theorem threadValue_chebyshev_unknot
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hK : Knot.unknot.IsotopicB K)
    {v : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hv : ∀ i, IsFraming (K.toPeriodOne.curve i) (v i))
    (hf : ∀ i, (⟨K.toPeriodOne, v, hv⟩ : SpatialFramedLink).framingNumber i = 0)
    (A : (PowerSeries ℂ)ˣ)
    (hA : (A : PowerSeries ℂ) = PowerSeries.rescale (1 / 16 : ℂ) (PowerSeries.exp ℂ))
    {N : ℕ} (hN : Even N) :
    threadValue A (⟨K.toPeriodOne, v, hv⟩ : SpatialFramedLink).toFramedLink
        (fun _ : Fin 1 => Polynomial.Chebyshev.S (PowerSeries ℂ) (N : ℤ)) =
      PowerSeries.rescale (1 / 4 : ℂ) (PowerSeries.map (algebraMap ℚ ℂ)
        (hbarSeries (qNat (isUnit_T (R := ℤ) 1).unit (N + 1)))) := by
  set F : SpatialFramedLink := ⟨K.toPeriodOne, v, hv⟩
  have hu : Knot.unlink 1 = Knot.unknot := by
    refine Knot.Link.ext fun i t => ?_
    change Knot.unlinkCurve i t = Knot.unknotCurve t
    simp [Knot.unlinkCurve, Knot.unknotCurve, Fin.fin_one_eq_zero i]
  have hiso : F.IsIsotopic CircleFraming.flatUnknot := by
    refine SpatialFramedLink.isIsotopic_of_isIsotopic_unlink_one ?_ (Canon.Link.isIsotopic_refl _)
      hf fun i => CircleFraming.framingNumber_flatUnknot i
    have h := (Knot.Link.isIsotopic_toPeriodOne hK).symm
    rwa [← hu, Knot.Link.toPeriodOne_unlink] at h
  have hD : (LinkDiagram.circles 1).RepresentsFramed F := by
    obtain ⟨L', hL', hiso'⟩ := BottomTangleExamples.circles_one_representsFramed
    exact ⟨L', hL', hiso'.trans hiso.symm⟩
  obtain ⟨κ, -, hκ⟩ := hD.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
  refine (threadValue_chebyshev_even hv hv κ hκ A hA (fun _ => N) fun _ => hN).trans ?_
  simp only [sub_self, zero_mul, zero_div, PowerSeries.rescale_zero_apply,
    PowerSeries.constantCoeff_exp, map_one, prod_const_one, one_mul]
  congr 2
  have h : (LinkDiagram.circles 1).coloredBracket (fun _ => (N : ℤ)) =
      quantumSquare (qNat (isUnit_T (R := ℤ) 1).unit (N + 1)) := by
    rw [LinkDiagram.coloredBracket_circle, ← Polynomial.eval_map, Polynomial.Chebyshev.map_S]
    refine (unknotColourValue_eq N).trans ?_
    rw [hN.neg_one_pow, one_mul, bracketQInt, show ((N : ℤ) + 1) = ((N + 1 : ℕ) : ℤ) by simp,
      qInt_natCast, qNat, qNat, map_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [quantumSquare, T_unit_zpow, eval₂_T, mul_one]
  rw [h, expSubst_quantumSquare]

end OhtsukiGauss

end
