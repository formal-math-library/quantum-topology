/-
Tests for the SO(3) invariant in the normalisation that is multiplicative under connected sum.
-/
import Canon.Export.Invariant.SO3KirbyMelvinValue
import Canon.LinkPoly.ColoredJones.Sanity
import Canon.LinkPoly.ColoredJonesRatio
import Canon.WRT.SO3.Sanity
import Canon.WRT.Witnesses.PoincareSphere
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.WRT.AnomalyFactor
import Canon.Lemmas.WRT.FramedKnotSum
import Canon.Lemmas.WRT.LinkSumUnique
import Canon.Lemmas.WRT.OddLevelPair
import Canon.Lemmas.WRT.OddLevelRoots
import Canon.Lemmas.WRT.SplitLink
import Canon.Lemmas.WRT.SurgeryDiagram

/-!
# Tests for `Export.IsSO3KirbyMelvinValue`

* the number is `η ^ n κ ^ (-σ) ⟨ω, …, ω⟩`, and times `η` it is the number `⟨M⟩'_r` of
  `WRT.IsPairValue` without link components; at `A = exp(π i / r)`, on diagrams without crossings,
  that is the number of `WRT.IsSO3Value`;
* all diagrams of a framed link give the same number, a link split by a plane the product of those
  of its parts, and the mirror image with the opposite framings the complex conjugate;
* the empty diagram and the unknots with framings `±1`, diagrams of the 3-sphere, give `1` at every
  root of the domain, the unknot with framing `0`, a diagram of `S¹ × S²`, gives `η⁻¹`, a split
  diagram of framed unknots, a connected sum of lens spaces, gives the product of theirs, and the
  left-handed trefoil with framing `-1` gives `1 + ζ (1 + ζ) (1 - ζ³)` at `r = 5`, where `ζ = a⁴`;
* the 3-sphere has the value `1` also at `4r`-th roots, `S¹ × S²` the value `√r / (2 sin(2π/r))`,
  the Poincaré homology sphere that of the trefoil, the empty manifold only the value `1`;
* the opposite orientation has the complex conjugate value, a disjoint union the product;
* there is no value at an even `r`, below `3` or at a root of another order.
-/

open scoped Manifold ContDiff

namespace Export.SO3KirbyMelvinValueSanity

open Complex Diagram WRT

noncomputable section

/-! ### Numbers of diagrams -/

/-- Link. At the roots of the domain the number is `η ^ n κ ^ (-σ) ⟨ω, …, ω⟩`. -/
theorem diagramValue_eq_kappa :
    ∀ (r : ℕ) (a : ℂˣ), Odd r → 3 ≤ r →
      (IsPrimitiveRoot (a : ℂ) (2 * r) ∨ IsPrimitiveRoot (a : ℂ) (4 * r)) →
      ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
        IsSO3KirbyMelvinValue.diagramValue r a D o f = eta r a ^ Fintype.card D.Component *
          kappa r a ^ (-((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).signature) *
            colouredSum a (levelColours r) D o f := by
  intro r a hr h3 ha D o f
  unfold IsSO3KirbyMelvinValue.diagramValue
  rw [← inv_kappa_eq hr h3 a ha, inv_zpow']
  ring

/-- Link. `η` times the number of a diagram is the number `η ^ (1 + n) κ ^ (-σ) ⟨ω, …, ω⟩` of the
pair invariant with all components surgery components, the source's `⟨M⟩'_r`. -/
theorem eta_mul_diagramValue :
    ∀ (r : ℕ) (a : ℂˣ), Odd r → 3 ≤ r →
      (IsPrimitiveRoot (a : ℂ) (2 * r) ∨ IsPrimitiveRoot (a : ℂ) (4 * r)) →
      ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      eta r a * IsSO3KirbyMelvinValue.diagramValue r a D o f =
        pairDiagramValue r a D o f fun _ => true := by
  intro r a hr h3 ha D o f
  have hc : Fintype.card {c : D.Component // (fun _ => true) c = true} =
      Fintype.card D.Component :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun c => rfl)
  have hs : (((framedLinkingMatrix D o f).submatrix
        (Subtype.val : {c // (fun _ : D.Component => true) c = true} → _) Subtype.val).map
          (Int.cast : ℤ → ℝ)).signature =
      ((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).signature := by
    rw [← Matrix.submatrix_map]
    exact Matrix.signature_submatrix_equiv (Equiv.subtypeUnivEquiv fun _ : D.Component => rfl) _
  rw [diagramValue_eq_kappa r a hr h3 ha]
  unfold pairDiagramValue colouredSum
  rw [hc, hs, pow_add, pow_one, mul_assoc, mul_assoc, mul_assoc]
  simp

/-- Link. At `A = exp(π i / r)` and on a diagram without crossings, `η` times the number of the
diagram is the number of `WRT.IsSO3Value`, whose value on the 3-sphere is `η`. -/
theorem eta_mul_diagramValue_eq_so3 :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      D.numCrossings = 0 →
      eta r (IsSO3Value.root r) *
          IsSO3KirbyMelvinValue.diagramValue r (IsSO3Value.root r) D o f =
        IsSO3Value.diagramValue r D o f := by
  intro r hr h3 D o f h
  have hη : eta r (IsSO3Value.root r) =
      ((2 * Real.sin (2 * Real.pi / r) / Real.sqrt r : ℝ) : ℂ) := by
    rw [eta_of_coe_eq hr _ rfl]
    congr 1
    ring
  rw [SO3Sanity.diagramValue_eq_even_of_numCrossings_eq_zero r hr h3 D o f h,
    diagramValue_eq_kappa r _ hr h3 (Or.inl (SO3Sanity.root_isPrimitiveRoot r (by omega)).1)]
  unfold kappa
  rw [levelColours_of_odd hr, hη, pow_add, pow_one]
  ring

/-- Value. The empty diagram, a diagram of the 3-sphere, gives `1` at every root. -/
theorem diagramValue_of_isEmpty :
    ∀ (r : ℕ) (a : ℂˣ) (D : PD) (o : D.Orientation) (f : D.Component → ℤ),
      IsEmpty D.Component → IsSO3KirbyMelvinValue.diagramValue r a D o f = 1 := by
  intro r a D o f hE
  unfold IsSO3KirbyMelvinValue.diagramValue
  rw [colouredSum_of_isEmpty, Matrix.signature, Matrix.posInertia_of_isEmpty,
    Matrix.negInertia_of_isEmpty, Fintype.card_eq_zero]
  simp

/-- The number on the round circle with framing `p`. -/
theorem diagramValue_unknot :
    ∀ (r : ℕ) (a : ℂˣ) (o : LinkPoly.roundCircle.Orientation) (p : ℤ),
      IsSO3KirbyMelvinValue.diagramValue r a LinkPoly.roundCircle o (fun _ => p) =
        eta r a * colouredStabilizer a (levelColours r) p *
          (eta r a * colouredStabilizer a (levelColours r) (-1)) ^ Int.sign p := by
  intro r a o p
  have hc : Fintype.card LinkPoly.roundCircle.Component = 1 :=
    LinkPoly.roundCircle.card_component_of_numCrossings_eq_zero rfl
  unfold IsSO3KirbyMelvinValue.diagramValue
  rw [colouredSum_of_numCrossings_eq_zero _ _ _ o _ rfl,
    signature_framedLinkingMatrix_of_numCrossings_eq_zero _ o _ rfl, Finset.prod_const,
    Finset.sum_const, Finset.card_univ, hc, pow_one, pow_one, one_smul]

/-- Value. The round circles with framings `1` and `-1`, diagrams of the 3-sphere, give `1`, as
the empty diagram does, at every root of the domain. -/
theorem diagramValue_unknot_one :
    ∀ (r : ℕ) (a : ℂˣ), Odd r → 3 ≤ r →
      (IsPrimitiveRoot (a : ℂ) (2 * r) ∨ IsPrimitiveRoot (a : ℂ) (4 * r)) →
      ∀ (o : LinkPoly.roundCircle.Orientation) (ε : ℤ), ε = 1 ∨ ε = -1 →
        IsSO3KirbyMelvinValue.diagramValue r a LinkPoly.roundCircle o (fun _ => ε) = 1 := by
  intro r a hr h3 ha o ε hε
  have hne := (eta_ne_zero_and_kappa_ne_zero hr h3 a ha).1
  have key := eta_sq_mul_kappa_zpow_mul_colouredStabilizer hr h3 a ha hε
  have hsign : Int.sign ε = ε := by rcases hε with rfl | rfl <;> rfl
  rw [diagramValue_unknot, hsign, ← inv_kappa_eq hr h3 a ha, inv_zpow']
  apply mul_left_cancel₀ hne
  rw [mul_one]
  linear_combination key

/-- Value. On a split diagram of framed unknots, a connected sum of lens spaces and copies of
`S¹ × S²`, the number is the product over the components of their numbers: the invariant is
multiplicative under connected sum. -/
theorem diagramValue_crossingless :
    ∀ (r : ℕ) (a : ℂˣ), Odd r → 3 ≤ r →
      (IsPrimitiveRoot (a : ℂ) (2 * r) ∨ IsPrimitiveRoot (a : ℂ) (4 * r)) →
      ∀ (D : PD) (o : D.Orientation) (f : D.Component → ℤ), D.numCrossings = 0 →
        ∀ o' : LinkPoly.roundCircle.Orientation,
        IsSO3KirbyMelvinValue.diagramValue r a D o f =
          ∏ c, IsSO3KirbyMelvinValue.diagramValue r a LinkPoly.roundCircle o' fun _ => f c := by
  intro r a hr h3 ha D o f h o'
  have hu : eta r a * colouredStabilizer a (levelColours r) (-1) ≠ 0 := by
    rw [← inv_kappa_eq hr h3 a ha]
    exact inv_ne_zero (eta_ne_zero_and_kappa_ne_zero hr h3 a ha).2
  have hz : ∀ (s : Finset D.Component) (g : D.Component → ℤ),
      (eta r a * colouredStabilizer a (levelColours r) (-1)) ^ (∑ c ∈ s, g c) =
        ∏ c ∈ s, (eta r a * colouredStabilizer a (levelColours r) (-1)) ^ g c := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert x t hx ih => rw [Finset.sum_insert hx, zpow_add₀ hu, Finset.prod_insert hx, ih]
  rw [IsSO3KirbyMelvinValue.diagramValue, colouredSum_of_numCrossings_eq_zero _ _ _ o _ h,
    signature_framedLinkingMatrix_of_numCrossings_eq_zero _ o _ h]
  simp only [diagramValue_unknot, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hz]

/-- Value. The round circle with framing `0`, a diagram of `S¹ × S²`, gives `η⁻¹`. -/
theorem diagramValue_unknot_zero :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ o : LinkPoly.roundCircle.Orientation,
      IsSO3KirbyMelvinValue.diagramValue r (IsSO3Value.root r) LinkPoly.roundCircle o (fun _ => 0) =
        ((Real.sqrt r / (2 * Real.sin (2 * Real.pi / r)) : ℝ) : ℂ) := by
  intro r hr h3 o
  have hne := eta_ne_zero_of_coe_eq hr h3 (IsSO3Value.root r) rfl
  have key := eta_sq_mul_colouredStabilizer_zero_of_coe_eq hr h3 (IsSO3Value.root r) rfl
  have hη : ((Real.sqrt r / (2 * Real.sin (2 * Real.pi / r)) : ℝ) : ℂ) =
      (eta r (IsSO3Value.root r))⁻¹ := by
    rw [eta_of_coe_eq hr _ rfl, ← Complex.ofReal_inv]
    congr 1
    rw [← mul_div_assoc, inv_div]
  rw [diagramValue_unknot, Int.sign_zero, zpow_zero, mul_one, hη]
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne]
  linear_combination key

/-- Property. The number depends only on the framed link: all its diagrams give the same. -/
theorem diagramValue_eq_of_isFramedDiagramOfSphere (r : ℕ) (a : ℂˣ) {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {D D' : PD}
    {o : D.Orientation} {o' : D'.Orientation} {f : D.Component → ℤ} {f' : D'.Component → ℤ}
    (h : D.IsFramedDiagramOfSphere o f L) (h' : D'.IsFramedDiagramOfSphere o' f' L) :
    IsSO3KirbyMelvinValue.diagramValue r a D o f =
      IsSO3KirbyMelvinValue.diagramValue r a D' o' f' := by
  have hs := inertia_framedLinkingMatrix_eq h h'
  obtain ⟨-, -, -, -, e, -⟩ := id h
  obtain ⟨-, -, -, -, e', -⟩ := id h'
  unfold IsSO3KirbyMelvinValue.diagramValue
  rw [colouredSum_eq_of_framedDiagrams a _ h h', Matrix.signature, Matrix.signature, hs.1, hs.2,
    Fintype.card_congr (e.trans e'.symm)]

/-- Property: connected sums. The number of a framed link of `ℝ³` that a plane splits into two
links is the product of their numbers. -/
theorem diagramValue_split {r : ℕ} {a : ℂˣ} (hr : Odd r) (h3 : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r) ∨ IsPrimitiveRoot (a : ℂ) (4 * r)) {n n' : ℕ}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (n + n')} {φ : Fin (n + n') → ℤ}
    (hK : ∀ i j s t, K (Fin.castAdd n' i) s 0 < 0 ∧ 0 < K (Fin.natAdd n j) t 0)
    {D D₁ D₂ : PD} {o : D.Orientation} {o₁ : D₁.Orientation} {o₂ : D₂.Orientation}
    {f : D.Component → ℤ} {f₁ : D₁.Component → ℤ} {f₂ : D₂.Component → ℤ}
    (h : D.IsFramedDiagramOfSphere o f ⟨K.toSphere, φ⟩)
    (h₁ : D₁.IsFramedDiagramOfSphere o₁ f₁
      ⟨(K.sublink (Fin.castAddEmb n')).toSphere, fun i => φ (Fin.castAdd n' i)⟩)
    (h₂ : D₂.IsFramedDiagramOfSphere o₂ f₂
      ⟨(K.sublink (Fin.natAddEmb n)).toSphere, fun j => φ (Fin.natAdd n j)⟩) :
    IsSO3KirbyMelvinValue.diagramValue r a D o f =
      IsSO3KirbyMelvinValue.diagramValue r a D₁ o₁ f₁ *
        IsSO3KirbyMelvinValue.diagramValue r a D₂ o₂ f₂ := by
  have hu : eta r a * colouredStabilizer a (levelColours r) (-1) ≠ 0 := by
    rw [← inv_kappa_eq hr h3 a ha]
    exact inv_ne_zero (eta_ne_zero_and_kappa_ne_zero hr h3 a ha).2
  have hc : Fintype.card D.Component = Fintype.card D₁.Component + Fintype.card D₂.Component := by
    obtain ⟨-, -, -, -, e, -⟩ := id h
    obtain ⟨-, -, -, -, e₁, -⟩ := id h₁
    obtain ⟨-, -, -, -, e₂, -⟩ := id h₂
    simp [Fintype.card_congr e, Fintype.card_congr e₁, Fintype.card_congr e₂]
  unfold IsSO3KirbyMelvinValue.diagramValue
  rw [colouredSum_split a _ hK h h₁ h₂, signature_split hK h h₁ h₂, zpow_add₀ hu, hc, pow_add]
  ring

/-- The mirror diagram with the opposite framings gives the complex conjugate number. -/
theorem diagramValue_mirror {r : ℕ} {a : ℂˣ} (hr : Odd r) (h3 : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r) ∨ IsPrimitiveRoot (a : ℂ) (4 * r)) (D : PD)
    (o : D.Orientation) (f : D.Component → ℤ) :
    IsSO3KirbyMelvinValue.diagramValue r a D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩
        (fun c => -f c) = starRingEnd ℂ (IsSO3KirbyMelvinValue.diagramValue r a D o f) := by
  have hA : starRingEnd ℂ (a : ℂ) = ((a⁻¹ : ℂˣ) : ℂ) := by
    rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj]
    rcases ha with ha | ha <;> exact ha.norm'_eq_one (by omega)
  have hη : starRingEnd ℂ (eta r a) = eta r a := by
    have h2 : starRingEnd ℂ ((a⁻¹ : ℂˣ) : ℂ) = (a : ℂ) := by rw [← hA, Complex.conj_conj]
    simp only [WRT.eta, map_div₀, map_sub, map_pow, map_mul, hA, h2, Complex.conj_I,
      Complex.conj_ofReal]
    rw [neg_mul, div_neg, ← neg_div, neg_sub]
  have hκ : starRingEnd ℂ (eta r a * colouredStabilizer a (levelColours r) (-1)) =
      (eta r a * colouredStabilizer a (levelColours r) (-1))⁻¹ := by
    rw [map_mul, hη, ← colouredStabilizer_neg hA, neg_neg, ← inv_kappa_eq hr h3 a ha, inv_inv]
    rfl
  unfold IsSO3KirbyMelvinValue.diagramValue
  rw [map_mul, map_mul, map_pow, map_zpow₀, hη, hκ, colouredSum_mirror hA, inv_zpow']
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (eta r a ^ ·)
    (@Fintype.card_congr _ _ (_) (_) (Equiv.refl _))) rfl) (congrArg
      ((eta r a * colouredStabilizer a (levelColours r) (-1)) ^ ·) ?_)
  have hM : (framedLinkingMatrix D.mirror ⟨o.out, o.out_edge, o.out_opp, o.loopDir⟩
      fun c => -f c).map (Int.cast : ℤ → ℝ) =
        -((framedLinkingMatrix D o f).map (Int.cast : ℤ → ℝ)).transpose := by
    rw [FurtherTheorems.IntegralForm.framedLinkingMatrix_mirror]
    ext i j
    exact Int.cast_neg _
  exact (congrArg (@Matrix.signature _ (_) (_)) hM).trans
    (FurtherTheorems.IntegralForm.signature_neg_transpose _ _ _ _ _)

/-- On a knot diagram with framing `ε = ±1` the number is the coloured bracket over that of the
unknot with framing `ε`. -/
theorem diagramValue_knot {r : ℕ} {a : ℂˣ} (hr : Odd r) (h3 : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r) ∨ IsPrimitiveRoot (a : ℂ) (4 * r)) (D : PD)
    (o : D.Orientation) (hD : Fintype.card D.Component = 1) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    colouredStabilizer a (levelColours r) ε ≠ 0 ∧
      IsSO3KirbyMelvinValue.diagramValue r a D o (fun _ => ε) =
        colouredSum a (levelColours r) D o (fun _ => ε) /
          colouredStabilizer a (levelColours r) ε := by
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hD
  have key := eta_sq_mul_kappa_zpow_mul_colouredStabilizer hr h3 a ha hε
  have hne := (eta_ne_zero_and_kappa_ne_zero hr h3 a ha).1
  have hs : colouredStabilizer a (levelColours r) ε ≠ 0 := fun h => hne (by
    rw [← key, h, mul_zero])
  have hM : (framedLinkingMatrix D o fun _ => ε).map (Int.cast : ℤ → ℝ) =
      Matrix.diagonal fun _ => (ε : ℝ) := by
    ext i j
    obtain rfl := Subsingleton.elim i j
    simp [framedLinkingMatrix]
  have hσ : ((framedLinkingMatrix D o fun _ => ε).map (Int.cast : ℤ → ℝ)).signature = ε := by
    rw [hM, Matrix.signature_diagonal]
    rcases hε with rfl | rfl <;> simp
  refine ⟨hs, ?_⟩
  rw [IsSO3KirbyMelvinValue.diagramValue, hσ, hD, pow_one, ← inv_kappa_eq hr h3 a ha, inv_zpow',
    eq_div_iff hs]
  refine mul_left_cancel₀ hne ?_
  linear_combination colouredSum a (levelColours r) D o (fun _ => ε) * key

/-- Value. The left-handed trefoil with framing `-1`, a diagram of the Poincaré homology sphere,
gives `1 + ζ (1 + ζ) (1 - ζ³)` at `r = 5`, where `ζ = a⁴`. -/
theorem diagramValue_trefoilLeft {a : ℂˣ}
    (ha : IsPrimitiveRoot (a : ℂ) (2 * 5) ∨ IsPrimitiveRoot (a : ℂ) (4 * 5))
    (o : Example.trefoilLeft.Orientation) :
    IsSO3KirbyMelvinValue.diagramValue 5 a Example.trefoilLeft o (fun _ => -1) =
      1 + (a : ℂ) ^ 4 * (1 + (a : ℂ) ^ 4) * (1 - ((a : ℂ) ^ 4) ^ 3) := by
  have hcard : Fintype.card Example.trefoilLeft.Component = 1 :=
    LinkPoly.CableWitness.card_component_values.2.2.2.1
  obtain ⟨hU⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hcard
  obtain ⟨hs, h⟩ := diagramValue_knot (by decide) (by norm_num) ha _ o hcard (Or.inr rfl)
  have hw : IsPrimitiveRoot ((a : ℂ) ^ 4) 5 := by
    rcases ha with ha | ha
    · exact (ha.pow (a := 2) (by norm_num) rfl).pow_of_coprime 2 (by norm_num) |> fun h => by
        rwa [← pow_mul] at h
    · exact ha.pow (by norm_num) rfl
  have h5 : ((a : ℂ) ^ 4) ^ 5 = 1 := hw.pow_eq_one
  have hΦ : ((a : ℂ) ^ 4) ^ 4 + ((a : ℂ) ^ 4) ^ 3 + ((a : ℂ) ^ 4) ^ 2 + (a : ℂ) ^ 4 + 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 (hw.ne_one (by norm_num)))
    linear_combination h5
  have hord : orderOf (a ^ 4) = 5 := (IsPrimitiveRoot.coe_units_iff.1
    (show IsPrimitiveRoot ((a ^ 4 : ℂˣ) : ℂ) 5 by push_cast; exact hw)).eq_orderOf.symm
  have hz : ∀ k : ℤ, ((a ^ (4 * k) : ℂˣ) : ℂ) = ((a : ℂ) ^ 4) ^ (k % 5).toNat := fun k => by
    have h1 := zpow_mod_orderOf (a ^ 4) k
    have h2 : a ^ (4 * k) = (a ^ 4) ^ (k % 5).toNat := by
      rw [hord] at h1
      rw [zpow_mul, ← zpow_natCast (a ^ 4), Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))]
      exact h1.symm
    rw [h2]
    push_cast
    rfl
  have hc : levelColours 5 = {0, 2} := by decide
  have hx : (Polynomial.Chebyshev.S ℂ (2 : ℕ)).eval (-((a ^ 2 : ℂˣ) : ℂ) - ((a ^ 2)⁻¹ : ℂˣ)) =
      ((a : ℂ) ^ 4) + 1 + ((a : ℂ) ^ 4) ^ 4 := by
    have h1 : (((a ^ 2)⁻¹ : ℂˣ) : ℂ) ^ 2 = ((a : ℂ) ^ 4) ^ 4 := by
      have := hz (-1)
      rw [← Units.val_pow_eq_pow_val, show ((a ^ 2)⁻¹ ^ 2 : ℂˣ) = a ^ (4 * (-1) : ℤ) by group, this]
      rfl
    have h2 : ((a ^ 2 : ℂˣ) : ℂ) * (((a ^ 2)⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv _
    rw [Nat.cast_ofNat, Polynomial.Chebyshev.S_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    rw [← h1]
    push_cast at h2 ⊢
    linear_combination 2 * h2
  have hμ : ((twistFactor a 2 ^ (-1 : ℤ) : ℂˣ) : ℂ) = ((a : ℂ) ^ 4) ^ 3 := by
    have := hz (-2)
    rw [twistFactor, show ((-1) ^ 2 * a ^ (2 * (2 + 2)) : ℂˣ) ^ (-1 : ℤ) = a ^ (4 * (-2) : ℤ) by
      rw [neg_one_sq, one_mul]; group, this]
    rfl
  have hJ : LinkPoly.coloredJonesAt a Example.trefoilLeft o 3 =
      ((a : ℂ) ^ 4 + 1 + ((a : ℂ) ^ 4) ^ 4) *
        (((a : ℂ) ^ 4) ^ 3 - ((a : ℂ) ^ 4) ^ 4 + (a : ℂ) ^ 4) := by
    have hT : ∀ (n k : ℤ) (m : ℕ), n = 4 * k → (k % 5).toNat = m →
        LaurentPolynomial.eval₂ (Int.castRingHom ℂ) a (LaurentPolynomial.T n) =
          ((a : ℂ) ^ 4) ^ m := fun n k m h h' => by
      rw [LaurentPolynomial.eval₂_T, h, hz, h']
    rw [← LinkPoly.eval₂_coloredJones,
      LinkPoly.ColoredJonesSanity.coloredJones_eq_of_card_component_eq_one _ o
        Example.trefoilLeftOrientation hcard 3,
      LinkPoly.ColoredJonesSanity.coloredJones_trefoilLeft_three]
    simp only [map_mul, map_add, map_sub, map_one, hT 4 1 1 rfl rfl, hT (-4) (-1) 4 rfl rfl,
      hT 8 2 2 rfl rfl, hT 20 5 0 rfl rfl, hT 28 7 2 rfl rfl, hT 32 8 3 rfl rfl,
      hT 36 9 4 rfl rfl, hT 40 10 0 rfl rfl, hT 44 11 1 rfl rfl]
    ring
  have hJ1 : LinkPoly.coloredJonesAt a Example.trefoilLeft o (0 + 1) = 1 := by
    rw [← LinkPoly.eval₂_coloredJones, LinkPoly.ColoredJonesSanity.coloredJones_one, map_one]
  have hμ0 : ((twistFactor a 0 ^ (-1 : ℤ) : ℂˣ) : ℂ) = 1 := by simp [twistFactor]
  rw [h, div_eq_iff hs, colouredSum_eq_sum_coloredJonesAt, colouredStabilizer_eq_sum, hc,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide), hx, hμ, hJ, hJ1, hμ0]
  generalize (a : ℂ) ^ 4 = w at hΦ ⊢
  rw [Nat.cast_zero, Polynomial.Chebyshev.S_zero, Polynomial.eval_one]
  linear_combination (-w - w ^ 6 + w ^ 8 + w ^ 10 - w ^ 11 + w ^ 12) * hΦ

/-! ### Values of manifolds -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {oM : Manifold.Orientation I M} {r : ℕ} {a : ℂˣ} {z : ℂ}

/-- Example. A manifold presented by a surgery diagram has the number of the diagram as a
value. -/
theorem of_isSurgeryDiagram (hr : Odd r) (h3 : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * r) ∨ IsPrimitiveRoot (a : ℂ) (4 * r))
    {D : PD} {o : D.Orientation} {f : D.Component → ℤ} (h : IsSurgeryDiagram D o f M oM) :
    IsSO3KirbyMelvinValue r a M oM (IsSO3KirbyMelvinValue.diagramValue r a D o f) := by
  obtain ⟨n, L, hD, hS⟩ := h
  have hz : IsSO3Value r M oM (IsSO3Value.diagramValue r D o f) :=
    ⟨hr, h3, D, o, f, ⟨n, L, hD, hS⟩, rfl⟩
  have := hz.connectedSpace
  have := hS.1
  let T : TopologicalSpace.Opens M := ⊤
  let φ : M ≃ₜ T :=
    { toFun := fun x => ⟨x, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := Continuous.subtype_mk continuous_id _
      continuous_invFun := continuous_subtype_val }
  have hφ : ContMDiff I I ∞ φ := Manifold.contMDiff_opens_iff.2 contMDiff_id
  have hT : IsSurgeryDiagram D o f T (oM.restrictOpens T) :=
    ⟨n, L, hD, hS.of_homeomorph φ hφ
      (Manifold.Orientation.Preserves.of_inverse (oM.restrictOpens_preserves T) (fun _ => rfl)
        ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero)
        (hφ.mdifferentiable (by norm_num)))⟩
  exact ⟨⟨h3, hr, ha⟩, 1, fun _ => T, fun _ => _, fun _ => isConnected_univ,
    fun x => ⟨0, trivial, fun i _ => Subsingleton.elim i 0⟩, fun _ => ⟨D, o, f, hT, rfl⟩,
    by simp⟩

/-- Value. The empty manifold has the value `1` and no other. -/
theorem iff_of_isEmpty [IsEmpty M] :
    IsSO3KirbyMelvinValue r a M oM z ↔
      (3 ≤ r ∧ Odd r ∧ (IsPrimitiveRoot (a : ℂ) (2 * r) ∨ IsPrimitiveRoot (a : ℂ) (4 * r))) ∧
        z = 1 := by
  constructor
  · rintro ⟨h, k, U, w, hc, -, -, rfl⟩
    have : IsEmpty (Fin k) := ⟨fun i => isEmptyElim (hc i).nonempty.choose⟩
    exact ⟨h, Finset.prod_of_isEmpty _⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h, 0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun x => isEmptyElim x,
      fun i => i.elim0, by simp⟩

/-- Property: reversal of the orientation gives the complex conjugate value. -/
theorem neg_orientation (h : IsSO3KirbyMelvinValue r a M oM z) :
    IsSO3KirbyMelvinValue r a M (-oM) (starRingEnd ℂ z) := by
  obtain ⟨⟨h3, hr, ha⟩, k, U, w, hU, hd, hw, rfl⟩ := h
  refine ⟨⟨h3, hr, ha⟩, k, U, fun i => starRingEnd ℂ (w i), hU, hd, fun i => ?_, map_prod _ _ _⟩
  obtain ⟨D, o, f, hD, hwi⟩ := hw i
  have ho : (-oM).restrictOpens (U i) = -(oM.restrictOpens (U i)) :=
    (Manifold.Orientation.eq_restrictOpens_of_preserves
      (Manifold.Orientation.preserves_neg_neg_iff.2 (oM.restrictOpens_preserves (U i)))).symm
  refine ⟨D.mirror, _, _, ho ▸ hD.mirror, ?_⟩
  rw [diagramValue_mirror hr h3 ha, ← hwi]

/-- Property: disjoint unions. The product of a value of `M` and a value of `M'` is a value of
`M ⊕ M'`. -/
theorem sum {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
    [IsManifold I ∞ M] [IsManifold I ∞ M'] {oM' : Manifold.Orientation I M'} {z' : ℂ}
    (h : IsSO3KirbyMelvinValue r a M oM z) (h' : IsSO3KirbyMelvinValue r a M' oM' z') :
    IsSO3KirbyMelvinValue r a (M ⊕ M') (oM.sum oM') (z * z') := by
  obtain ⟨hr, k, U, w, hc, hU, hw, rfl⟩ := h
  obtain ⟨-, k', U', w', hc', hU', hw', rfl⟩ := h'
  let V : Fin k ⊕ Fin k' → TopologicalSpace.Opens (M ⊕ M') := Sum.elim
    (fun i => ⟨Sum.inl '' (U i : Set M), isOpenMap_inl _ (U i).2⟩)
    (fun j => ⟨Sum.inr '' (U' j : Set M'), isOpenMap_inr _ (U' j).2⟩)
  let e : Fin k ⊕ Fin k' ≃ Fin (k + k') := finSumFinEquiv
  have hV : ∀ x, ∃! i, x ∈ V i := by
    rintro (x | x)
    · obtain ⟨i, hi, hu⟩ := hU x
      refine ⟨Sum.inl i, ⟨x, hi, rfl⟩, ?_⟩
      rintro (j | j) ⟨y, hy, hyx⟩
      · rw [hu j (Sum.inl_injective hyx ▸ hy)]
      · cases hyx
    · obtain ⟨i, hi, hu⟩ := hU' x
      refine ⟨Sum.inr i, ⟨x, hi, rfl⟩, ?_⟩
      rintro (j | j) ⟨y, hy, hyx⟩
      · cases hyx
      · rw [hu j (Sum.inr_injective hyx ▸ hy)]
  refine ⟨hr, k + k', V ∘ e.symm, Sum.elim w w' ∘ e.symm, fun i => ?_, fun x => ?_, fun i => ?_, ?_⟩
  · show IsConnected (V (e.symm i) : Set (M ⊕ M'))
    rcases e.symm i with i | j
    · exact (hc i).image _ continuous_inl.continuousOn
    · exact (hc' j).image _ continuous_inr.continuousOn
  · obtain ⟨i, hi, hu⟩ := hV x
    exact ⟨e i, by simpa using hi, fun j hj => e.symm_apply_eq.1 (hu _ hj)⟩
  · show ∃ D o f, IsSurgeryDiagram D o f (V (e.symm i))
      ((oM.sum oM').restrictOpens (V (e.symm i))) ∧
        Sum.elim w w' (e.symm i) = IsSO3KirbyMelvinValue.diagramValue r a D o f
    rcases e.symm i with i | j
    · obtain ⟨D, o, f, hD, hz⟩ := hw i
      have hi : Topology.IsEmbedding fun x : U i => (Sum.inl (x : M) : M ⊕ M') :=
        Topology.IsEmbedding.inl.comp Topology.IsEmbedding.subtypeVal
      exact ⟨D, o, f, hD.of_opens (hi.toHomeomorph.trans (Homeomorph.setCongr (by
        ext y; simp [V]))) ContMDiff.inl (fun x => Manifold.Orientation.preserves_inl oM oM' x)
        fun _ => rfl, hz⟩
    · obtain ⟨D, o, f, hD, hz⟩ := hw' j
      have hi : Topology.IsEmbedding fun x : U' j => (Sum.inr (x : M') : M ⊕ M') :=
        Topology.IsEmbedding.inr.comp Topology.IsEmbedding.subtypeVal
      exact ⟨D, o, f, hD.of_opens (hi.toHomeomorph.trans (Homeomorph.setCongr (by
        ext y; simp [V]))) ContMDiff.inr (fun x => Manifold.Orientation.preserves_inr oM oM' x)
        fun _ => rfl, hz⟩
  · rw [← Fintype.prod_equiv e (Sum.elim w w') _ fun x => by simp, Fintype.prod_sum_type]
    rfl

end General

/-- Non-example. No value at an even `r`, at `r < 3`, or at a root of another order than `2r` and
`4r`: for instance none at `r = 4`, none at `r = 1` and none at `a = 1`. -/
theorem not_isSO3KirbyMelvinValue :
    ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
      [IsManifold (𝓡 3) 1 M] (oM : Manifold.Orientation (𝓡 3) M) (r : ℕ) (a : ℂˣ) (z : ℂ),
      ¬ IsSO3KirbyMelvinValue 4 a M oM z ∧ ¬ IsSO3KirbyMelvinValue 1 a M oM z ∧
        ¬ IsSO3KirbyMelvinValue r 1 M oM z := by
  intro M _ _ _ oM r a z
  refine ⟨fun h => ?_, fun h => absurd h.1.1 (by norm_num), fun h => ?_⟩
  · exact absurd h.1.2.1 (by decide)
  · rcases h.1.2.2 with h2 | h2 <;>
      (rw [Units.val_one, IsPrimitiveRoot.one_left_iff] at h2; omega)

/-- Example. The 3-sphere has the value `1` at every primitive root of order `2r` or `4r`: the
invariant
is normalised to be multiplicative under connected sum. -/
theorem sphere :
    ∀ (r : ℕ) (a : ℂˣ), Odd r → 3 ≤ r →
      (IsPrimitiveRoot (a : ℂ) (2 * r) ∨ IsPrimitiveRoot (a : ℂ) (4 * r)) →
      IsSO3KirbyMelvinValue r a (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (Manifold.sphereOrientation 3) 1 := by
  intro r a hr h3 ha
  obtain ⟨e, he⟩ := Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unlink 0
    (fun i : Fin 0 => i.elim0) (Example.unlinkOrientation 0 fun i => i.elim0)
  have hE : IsEmpty (Example.unlink 0).Component :=
    Fintype.card_eq_zero_iff.mp
      ((Example.unlink 0).card_component_of_numCrossings_eq_zero rfl)
  have key := of_isSurgeryDiagram hr h3 ha (D := Example.unlink 0)
    ⟨0, _, he, Kirby.isSurgery_sphere_of_fin_zero _⟩
  exact diagramValue_of_isEmpty r a (Example.unlink 0) _ _ hE ▸ key

/-- Value. The Poincaré homology sphere `M`, surgery on the left-handed trefoil with framing `-1`,
has the value `1 + ζ (1 + ζ) (1 - ζ³)` at `r = 5`, where `ζ = a⁴`, and with the opposite
orientation the complex conjugate. -/
theorem exists_poincareSphere :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M)
      (_ : IsManifold (𝓡 3) 1 M) (oM : Manifold.Orientation (𝓡 3) M),
      Manifold3.IsIntegralHomologySphere (𝓡 3) M ∧
        IsSurgeryDiagram Example.trefoilLeft Example.trefoilLeftOrientation (fun _ => -1) M oM ∧
        ∀ a : ℂˣ, IsPrimitiveRoot (a : ℂ) (2 * 5) ∨ IsPrimitiveRoot (a : ℂ) (4 * 5) →
          IsSO3KirbyMelvinValue 5 a M oM
              (1 + (a : ℂ) ^ 4 * (1 + (a : ℂ) ^ 4) * (1 - ((a : ℂ) ^ 4) ^ 3)) ∧
            IsSO3KirbyMelvinValue 5 a M (-oM) (starRingEnd ℂ
              (1 + (a : ℂ) ^ 4 * (1 + (a : ℂ) ^ 4) * (1 - ((a : ℂ) ^ 4) ^ 3))) := by
  obtain ⟨M, i₁, i₂, i₃, o, -, hD, hM⟩ := PoincareSphere.exists_isSurgeryDiagram_trefoilLeft
  refine ⟨M, i₁, i₂, inferInstance, o, hM, hD, fun a ha => ?_⟩
  have h := of_isSurgeryDiagram (by decide) (by norm_num) ha hD
  rw [diagramValue_trefoilLeft ha] at h
  exact ⟨h, neg_orientation h⟩

/-- Value. `S¹ × S²` has the value `√r / (2 sin(2π/r))` at `A = exp(π i / r)`. -/
theorem circle_prod_sphere :
    ∀ (r : ℕ), Odd r → 3 ≤ r → ∀ o : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
        (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      IsSO3KirbyMelvinValue r (IsSO3Value.root r)
        (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) o
        ((Real.sqrt r / (2 * Real.sin (2 * Real.pi / r)) : ℝ) : ℂ) := by
  intro r hr h3 o
  have o₁ : Example.unknot.Orientation := Example.unlinkOrientation 1 fun _ => true
  rw [← diagramValue_unknot_zero r hr h3 o₁]
  show IsSO3KirbyMelvinValue r (IsSO3Value.root r) _ o
    (IsSO3KirbyMelvinValue.diagramValue r (IsSO3Value.root r) Example.unknot o₁ fun _ => 0)
  exact of_isSurgeryDiagram hr h3 (Or.inl (SO3Sanity.root_isPrimitiveRoot r (by omega)).1)
    ⟨1, ⟨(Knot.unlink 1).toSphere, fun _ => 0⟩,
      Diagram.FramedDiagramSanity.isFramedDiagramOfSphere_unknot 0 o₁,
      Kirby.isSurgery_unlink_one_toSphere_zero o⟩

end

end Export.SO3KirbyMelvinValueSanity
