import Canon.Lemmas.FurtherTheorems.TangleCobordism.LocalDuality

/-!
# The circle with one crossing

The basis elements of the complex of the kink and its differentials, for the tests of the maps
assigned to movies.
-/

noncomputable section

namespace KhovanovRozansky.Test

open CategoryTheory MatrixFactorization MvPolynomial

open scoped DirectSum

variable (n : ℕ)

/-- A kink with a crossing of negative sign. -/
abbrev kink : Σ P : Diagram.PD, P.Orientation :=
  ⟨@Diagram.PD.mk 1 (fun d => (0, ![1, 0, 3, 2] d.2)) (by decide) (by decide)
      (Diagram.PD.overOfOdd (fun _ => true)) (Diagram.PD.overOfOdd_rot _) 0 ⟨by decide⟩,
    ⟨fun d => d.2 == 0 || d.2 == 3, by decide, by decide, fun i => i.elim0⟩⟩

/-- The crossing. -/
abbrev c0 : (TangleB.PD.ofLinkCode kink.1).Crossing := ⟨0, by decide⟩

/-- Its marking with one mark on each of the two segments. -/
abbrev km : LinkMarking kink := minimalMarking kink

/-- The mark on the segment at the first two darts. -/
def markA : km.MarkVar := km.markAt (⟨0, by decide⟩, 0)

/-- The mark on the other segment. -/
def markB : km.MarkVar := km.markAt (⟨0, by decide⟩, 2)

/-- The choices at the crossing. -/
def kinkGen (g : Bool × (Fin 2 ⊕ Fin 2)) : km.Index 2
  | .inl _ => g
  | .inr (.inl a) => Fin.elim0 (α := Fin 2) (Fin.cast (by decide +kernel) a)
  | .inr (.inr q) => Fin.elim0 (α := Fin 2) (Fin.cast (by decide +kernel) q)

/-- The kink has only the choices at its crossing. -/
theorem eq_kinkGen (γ : km.Index 2) : ∃ g, γ = kinkGen g := by
  refine ⟨γ (.inl c0), funext ?_⟩
  rintro (c | a | q)
  · obtain rfl : c = c0 := Subsingleton.elim (α := Fin 1) _ _
    rfl
  · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) a)
  · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)

/-- The coefficient of the first mark at the second even element of the oriented resolution, times
the second even element of the wide edge. -/
def kinkHomotopy : km.Chain 2 →ₗ[ℚ] km.Chain 2 :=
  ((MvPolynomial.lcoeff ℚ (Finsupp.single markA 1)).restrictScalars ℚ ∘ₗ
      (Finsupp.lapply (R := MvPolynomial km.MarkVar ℚ)
        (kinkGen (false, .inl 1))).restrictScalars ℚ).smulRight
    (Finsupp.single (kinkGen (true, .inl 1)) 1)

/-- The map that this homotopy makes null homotopic. -/
def kinkNull : km.Chain 2 →ₗ[ℚ] km.Chain 2 :=
  (km.edgeDifferential 2).restrictScalars ℚ ∘ₗ kinkHomotopy +
    kinkHomotopy ∘ₗ (km.edgeDifferential 2).restrictScalars ℚ

/-- The factorization differential of the kink on a choice. -/
theorem factorDifferential_kinkGen (g : Bool × (Fin 2 ⊕ Fin 2)) :
    km.factorDifferential 2 (Finsupp.single (kinkGen g) 1) =
      ∑ h : Bool × (Fin 2 ⊕ Fin 2), Finsupp.single (kinkGen h)
        (if h.1 = g.1 then resolutionBlocks 2 g.1 markA markB markB markA h.2 g.2
          else 0) := by
  rw [LinkMarking.factorDifferential_single]
  have hu : ∀ r : km.Position, r = .inl c0 := by
    rintro (c | a | q)
    · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _)
    · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) a)
    · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)
  rw [Finset.sum_eq_single (Sum.inl c0) (fun r _ hr => absurd (hu r) hr)
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_zero fun s _ => if_neg (by rw [hu s]; exact lt_irrefl _)]
  simp only [LinkMarking.genFinset, LinkMarking.dEntry]
  rw [show paritySign 0 = 1 from rfl, one_smul]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hupd : Function.update (kinkGen g) (Sum.inl c0) h = kinkGen h := by
    funext r
    obtain rfl := hu r
    exact Function.update_self _ _ _
  rw [hupd]
  rfl

/-- The second even element of the wide edge of the kink is a cycle. -/
theorem factorDifferential_kinkGen_wide :
    km.factorDifferential 2 (Finsupp.single (kinkGen (true, .inl 1)) 1) = 0 := by
  have hz : ∀ z, resolutionBlocks 2 true markA markB markB markA z (.inl 1) = 0 := by
    rintro (z | z) <;> fin_cases z <;> simp [resolutionBlocks, resolutionOneMatrices]
    ring
  rw [factorDifferential_kinkGen]
  refine Finset.sum_eq_zero fun h _ => ?_
  by_cases hh : h.1 = true <;> simp [hh, hz]

/-- The coefficient read by the homotopy vanishes on boundaries. -/
theorem coeff_factorDifferential_kink (v : km.Chain 2) :
    coeff (Finsupp.single markA 1)
      (km.factorDifferential 2 v (kinkGen (false, .inl 1))) = 0 := by
  have hinj : ∀ h h', kinkGen h = kinkGen h' → h = h' := fun _ _ e => congrFun e (.inl c0)
  have hq : ∀ (x : km.MarkVar) (w : MvPolynomial km.MarkVar ℚ),
      coeff (Finsupp.single markA 1) (w * X x ^ 2) = 0 := fun x w => by
    classical
    rw [X_pow_eq_monomial, coeff_mul_monomial', if_neg]
    intro hle
    have := hle x
    by_cases hx : markA = x
    · subst hx; simp at this
    · simp [Finsupp.single_eq_of_ne (Ne.symm hx)] at this
  have hpoly : ∀ x : km.MarkVar,
      arcPoly 2 (X x : MvPolynomial km.MarkVar ℚ) (X x) = C 3 * X x ^ 2 := fun x => by
    rw [map_ofNat]; simp [arcPoly, Finset.sum_range_succ]; ring
  have hr : ∀ (g : Bool × (Fin 2 ⊕ Fin 2)) (w : MvPolynomial km.MarkVar ℚ),
      coeff (Finsupp.single markA 1)
        (w * if false = g.1 then resolutionBlocks 2 g.1 markA markB markB markA (.inl 1) g.2
          else 0) = 0 := by
    rintro ⟨b, g⟩ w
    cases b
    · rcases g with g | g <;> fin_cases g <;>
        simp [resolutionBlocks, resolutionZeroMatrices, hpoly, ← mul_assoc, hq]
    · simp
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, coeff_add, hv, hw, add_zero]
  | single δ w =>
    obtain ⟨g, rfl⟩ := eq_kinkGen δ
    rw [← mul_one w, ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
      factorDifferential_kinkGen, Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (false, Sum.inl (1 : Fin 2))
      (fun h _ hh => Finsupp.single_eq_of_ne fun e => hh (hinj _ _ e).symm)
      (fun h => absurd (Finset.mem_univ _) h), Finsupp.single_eq_same]
    exact hr g w

/-- The edges of a kink. -/
def kinkEdges : Fin 1 × ZMod 4 → Fin 1 × ZMod 4 := fun d => (0, ![1, 0, 3, 2] d.2)

/-- The diagram of the unknot with one crossing, of either sign. -/
abbrev kinks : Bool → Σ P : Diagram.PD, P.Orientation
  | true => ⟨@Diagram.PD.mk 1 kinkEdges (by decide) (by decide)
      (Diagram.PD.overOfOdd (fun _ => true)) (Diagram.PD.overOfOdd_rot _) 0 ⟨by decide⟩,
    ⟨fun d => d.2 == 1 || d.2 == 2, by decide, by decide, fun i => i.elim0⟩⟩
  | false => ⟨@Diagram.PD.mk 1 kinkEdges (by decide) (by decide)
      (Diagram.PD.overOfOdd (fun _ => false)) (Diagram.PD.overOfOdd_rot _) 0 ⟨by decide⟩,
    ⟨fun d => d.2 == 1 || d.2 == 2, by decide, by decide, fun i => i.elim0⟩⟩

/-- The choice at the one crossing of a kink. -/
def crossingGen : ∀ (s : Bool), Bool × (Fin 2 ⊕ Fin 2) → (minimalMarking (kinks s)).Index n
  | true, g => fun r => match r with
    | .inl _ => g
    | .inr (.inl a) => Fin.elim0 (α := Fin 2) (Fin.cast (by decide +kernel) a)
    | .inr (.inr q) => Fin.elim0 (α := Fin n) (Fin.cast (by decide +kernel) q)
  | false, g => fun r => match r with
    | .inl _ => g
    | .inr (.inl a) => Fin.elim0 (α := Fin 2) (Fin.cast (by decide +kernel) a)
    | .inr (.inr q) => Fin.elim0 (α := Fin n) (Fin.cast (by decide +kernel) q)

/-- The projection to the terms of the kink in height `-1`, those of the wide edge. -/
def wideProjection : km.Chain 2 →ₗ[ℚ] km.Chain 2 :=
  (Finsupp.linearCombination (MvPolynomial km.MarkVar ℚ) fun γ =>
    if (km.indexEquiv 2 γ).1 = -1 then Finsupp.single γ 1 else 0).restrictScalars ℚ

/-- A coordinate of the projection. -/
theorem wideProjection_apply (v : km.Chain 2) (γ : km.Index 2) :
    wideProjection v γ = if (km.indexEquiv 2 γ).1 = -1 then v γ else 0 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, Finsupp.add_apply, hv, hw]
    split_ifs <;> simp
  | single δ w =>
    by_cases h : δ = γ
    · subst h
      by_cases hh : (km.indexEquiv 2 δ).1 = -1 <;> simp [wideProjection, hh]
    · by_cases hh : (km.indexEquiv 2 δ).1 = -1 <;>
        simp [wideProjection, hh, Finsupp.single_eq_of_ne (Ne.symm h)]

/-- The kink is in height `-1` at the wide edge and in height `0` at the oriented resolution. -/
theorem height_kinkGen (g : Bool × (Fin 2 ⊕ Fin 2)) :
    (km.indexEquiv 2 (kinkGen g)).1 = if g.1 then -1 else 0 := by
  obtain ⟨b, g⟩ := g
  cases b <;> rfl

/-- The differential of the complex of the kink on a choice. -/
theorem edgeDifferential_kinkGen (g : Bool × (Fin 2 ⊕ Fin 2)) :
    km.edgeDifferential 2 (Finsupp.single (kinkGen g) 1) =
      ∑ h : Bool × (Fin 2 ⊕ Fin 2), Finsupp.single (kinkGen h)
        (if g.1 = true ∧ h.1 = false then chiBlocks 2 g.1 markA markB markB markA h.2 g.2
          else 0) := by
  rw [LinkMarking.edgeDifferential_single]
  have hu : ∀ r : km.Position, r = .inl c0 := by
    rintro (c | a | q)
    · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _)
    · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) a)
    · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)
  rw [Finset.sum_eq_single (Sum.inl c0) (fun r _ hr => absurd (hu r) hr)
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_zero fun s _ => if_neg (by rw [hu s]; exact lt_irrefl _)]
  simp only [LinkMarking.genFinset, LinkMarking.eEntry]
  rw [Int.negOnePow_zero, Units.val_one, one_smul]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hupd : Function.update (kinkGen g) (Sum.inl c0) h = kinkGen h := by
    funext r
    obtain rfl := hu r
    exact Function.update_self _ _ _
  rw [hupd]
  rfl

/-- The two marks of the kink differ. -/
theorem markB_ne_markA : markB ≠ markA := fun e =>
  absurd (congrArg (km.markLocation) e) (by decide +kernel)

/-- The differential of the complex takes the second even element of the wide edge to the
difference of the marks times that of the oriented resolution. -/
theorem edgeDifferential_kinkGen_wide :
    km.edgeDifferential 2 (Finsupp.single (kinkGen (true, .inl 1)) 1) =
      Finsupp.single (kinkGen (false, .inl 1))
        (X markA - X markB : MvPolynomial km.MarkVar ℚ) := by
  rw [edgeDifferential_kinkGen]
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_two, chiBlocks, chiOneMatrices]

/-- The terms of the wide edge are reached by no differential of the complex. -/
theorem edgeDifferential_apply_wide (v : km.Chain 2) (x : Fin 2 ⊕ Fin 2) :
    km.edgeDifferential 2 v (kinkGen (true, x)) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, add_zero]
  | single δ w =>
    obtain ⟨g, rfl⟩ := eq_kinkGen δ
    rw [← mul_one w, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, edgeDifferential_kinkGen,
      Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single (true, x)
      (fun h _ hh => Finsupp.single_eq_of_ne fun e => hh (congrFun e (.inl c0)).symm)
      (fun h => absurd (Finset.mem_univ _) h), Finsupp.single_eq_same]
    simp

/-- For `n = 2` the two polynomials of the wide edge of the kink. -/
theorem wideEdgeU_kink {A : Type} [CommRing A] (a b : A) :
    wideEdgeU₁ 2 a b b a = 3 * (a + b) ^ 2 - 3 * (a * b) ∧
      wideEdgeU₂ 2 a b b a = -3 * (a + b) := by
  constructor
  · have h : powerSumPoly 2 (Polynomial.X : Polynomial A) (Polynomial.C (a * b)) =
        Polynomial.C (-3 * (a * b)) * Polynomial.X ^ 1 + Polynomial.C 1 * Polynomial.X ^ 3 := by
      simp [powerSumPoly, Polynomial.dickson_add_two, Polynomial.dickson_one,
        Polynomial.dickson_zero, map_ofNat]
      ring
    show ((powerSumPoly 2 (Polynomial.X : Polynomial A) (Polynomial.C (a * b))).sum fun i r =>
      r * ↑(Polynomial.powSubPowFactor (a + b) (b + a) i)) = _
    rw [h, Polynomial.sum_add_index _ _ _ (fun i => zero_mul _) (fun i p q => add_mul p q _),
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.sum_monomial_index, Polynomial.sum_monomial_index]
    · simp [Polynomial.powSubPowFactor]
      ring
    all_goals simp
  · have h : powerSumPoly 2 (Polynomial.C (b + a)) (Polynomial.X : Polynomial A) =
        Polynomial.C ((b + a) ^ 3) + Polynomial.C (-3 * (b + a)) * Polynomial.X ^ 1 := by
      simp [powerSumPoly, Polynomial.dickson_add_two, Polynomial.dickson_one,
        Polynomial.dickson_zero, map_ofNat]
      ring
    show ((powerSumPoly 2 (Polynomial.C (b + a)) (Polynomial.X : Polynomial A)).sum fun i r =>
      r * ↑(Polynomial.powSubPowFactor (a * b) (b * a) i)) = _
    rw [h, Polynomial.sum_add_index _ _ _ (fun i => zero_mul _) (fun i p q => add_mul p q _),
      Polynomial.sum_C_index (by simp), Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.sum_monomial_index]
    · simp [Polynomial.powSubPowFactor]
      ring
    · simp

/-- The rank-one map that reads the rational coefficient at the second even element of the wide
edge and gives the boundary of the first odd one. -/
def kinkShift : km.Chain 2 →ₗ[ℚ] km.Chain 2 :=
  ((MvPolynomial.lcoeff ℚ 0).restrictScalars ℚ ∘ₗ
      (Finsupp.lapply (R := MvPolynomial km.MarkVar ℚ)
        (kinkGen (true, .inl 1))).restrictScalars ℚ).smulRight
    (km.factorDifferential 2 (Finsupp.single (kinkGen (true, .inr 0)) 1))

/-- The boundary that it gives. -/
theorem factorDifferential_kinkGen_odd :
    km.factorDifferential 2 (Finsupp.single (kinkGen (true, .inr 0)) 1) =
      Finsupp.single (kinkGen (true, .inl 1))
        (-3 * (X markA + X markB) : MvPolynomial km.MarkVar ℚ) := by
  rw [factorDifferential_kinkGen]
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_two, resolutionBlocks,
    resolutionOneMatrices, wideEdgeU_kink]

/-- The differential of the complex on the first odd element of the wide edge. -/
theorem edgeDifferential_kinkGen_odd :
    km.edgeDifferential 2 (Finsupp.single (kinkGen (true, .inr 0)) 1) =
      Finsupp.single (kinkGen (false, .inr 0)) 1 + Finsupp.single (kinkGen (false, .inr 1)) 1 := by
  rw [edgeDifferential_kinkGen]
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_two, chiBlocks, chiOneMatrices]

/-- The two differentials commute on that element. -/
theorem differentials_commute_kinkGen_odd :
    km.edgeDifferential 2 (km.factorDifferential 2 (Finsupp.single (kinkGen (true, .inr 0)) 1)) =
      km.factorDifferential 2
        (km.edgeDifferential 2 (Finsupp.single (kinkGen (true, .inr 0)) 1)) := by
  have hq : arcPoly 2 (X markA) (X markA : MvPolynomial km.MarkVar ℚ) = 3 * X markA ^ 2 ∧
      arcPoly 2 (X markB) (X markB : MvPolynomial km.MarkVar ℚ) = 3 * X markB ^ 2 := by
    constructor <;> (simp [arcPoly, Finset.sum_range_succ]; ring)
  rw [factorDifferential_kinkGen_odd, edgeDifferential_kinkGen_odd, map_add,
    ← mul_one (-3 * _), ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
    edgeDifferential_kinkGen_wide, factorDifferential_kinkGen, factorDifferential_kinkGen]
  simp [Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_two, resolutionBlocks,
    resolutionZeroMatrices, hq]
  refine Finsupp.ext fun γ => ?_
  by_cases h : γ = kinkGen (false, .inl 1)
  · subst h
    simp
    ring
  · simp [Finsupp.single_eq_of_ne h]

/-- The rational coefficient at the second even element of the wide edge vanishes on boundaries of
the factorizations. -/
theorem constantCoeff_factorDifferential_wide (v : km.Chain 2) :
    coeff 0 (km.factorDifferential 2 v (kinkGen (true, .inl 1))) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, coeff_add, hv, hw, add_zero]
  | single δ w =>
    obtain ⟨⟨b, g⟩, rfl⟩ := eq_kinkGen δ
    rw [← mul_one w, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, factorDifferential_kinkGen,
      Finsupp.smul_apply, Finsupp.finsetSum_apply, Finset.sum_eq_single (true, Sum.inl (1 : Fin 2))
      (fun h _ hh => Finsupp.single_eq_of_ne fun e => hh (congrFun e (.inl c0)).symm)
      (fun h => absurd (Finset.mem_univ _) h), Finsupp.single_eq_same, smul_eq_mul,
      ← constantCoeff_eq, map_mul]
    cases b
    · simp
    · rcases g with g | g <;> fin_cases g <;>
        simp [resolutionBlocks, resolutionOneMatrices, wideEdgeU_kink]

/-- That map does not commute with the differential of the complex. -/
theorem edgeDifferential_comp_kinkShift_ne :
    (km.edgeDifferential 2).restrictScalars ℚ ∘ₗ kinkShift ≠
      kinkShift ∘ₗ (km.edgeDifferential 2).restrictScalars ℚ := by
  classical
  intro e
  have happ : ∀ v, kinkShift v = coeff 0 (v (kinkGen (true, .inl 1))) •
      km.factorDifferential 2 (Finsupp.single (kinkGen (true, .inr 0)) 1) := fun v => rfl
  have hw : ∀ q : MvPolynomial km.MarkVar ℚ,
      km.edgeDifferential 2 (Finsupp.single (kinkGen (true, .inl 1)) q) =
        Finsupp.single (kinkGen (false, .inl 1)) (q * (X markA - X markB)) := fun q => by
    have h0 : (Finsupp.single (kinkGen (true, .inl 1)) q : km.Chain 2) =
        q • (Finsupp.single (kinkGen (true, .inl 1)) 1 : km.Chain 2) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h0, map_smul, edgeDifferential_kinkGen_wide, Finsupp.smul_single, smul_eq_mul]
  have h1 : coeff 0 ((Finsupp.single (kinkGen (true, .inl 1)) 1 : km.Chain 2)
      (kinkGen (true, .inl 1))) = 1 := by
    rw [Finsupp.single_eq_same, ← constantCoeff_eq, map_one]
  have e' := LinearMap.congr_fun e (Finsupp.single (kinkGen (true, .inl 1)) 1)
  simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] at e'
  rw [happ, happ, edgeDifferential_apply_wide, coeff_zero, zero_smul, h1, one_smul,
    factorDifferential_kinkGen_odd, hw] at e'
  have e'' := congrArg (fun p => coeff (Finsupp.single markA 2) p) (Finsupp.single_eq_zero.1 e')
  simp only [coeff_zero] at e''
  rw [show (-3 * (X markA + X markB) * (X markA - X markB) : MvPolynomial km.MarkVar ℚ) =
      C (-3) * (X markA ^ 2 - X markB ^ 2) by rw [map_neg, map_ofNat]; ring,
    coeff_C_mul, coeff_sub, coeff_X_pow, coeff_X_pow, if_pos rfl,
    if_neg fun h => markB_ne_markA (by
      simpa [Finsupp.single_eq_single_iff] using h)] at e''
  norm_num at e''

/-- The kink with its crossing changed: its wide edge is in degree `1`. -/
abbrev kinkChanged : Σ P : Diagram.PD, P.Orientation :=
  ⟨@Diagram.PD.mk 1 (fun d => (0, ![1, 0, 3, 2] d.2)) (by decide) (by decide)
      (Diagram.PD.overOfOdd (fun _ => false)) (Diagram.PD.overOfOdd_rot _) 0 ⟨by decide⟩,
    ⟨fun d => d.2 == 0 || d.2 == 3, by decide, by decide, fun i => i.elim0⟩⟩

/-- Its marking with one mark on each segment. -/
abbrev kmc : LinkMarking kinkChanged := minimalMarking kinkChanged

/-- The marks of the kink are those of the changed one. -/
def markCopy : km.MarkVar → kmc.MarkVar := fun x => x

/-- The choices at the changed crossing. -/
def changedGen (g : Bool × (Fin 2 ⊕ Fin 2)) : kmc.Index 2
  | .inl _ => g
  | .inr (.inl a) => Fin.elim0 (α := Fin 2) (Fin.cast (by decide +kernel) a)
  | .inr (.inr q) => Fin.elim0 (α := Fin 2) (Fin.cast (by decide +kernel) q)

/-- The changed kink has only the choices at its crossing. -/
theorem kmc_position (r : kmc.Position) : r = .inl (⟨0, by decide⟩ : Fin 1) := by
  rcases r with c | a | q
  · exact congrArg Sum.inl (Subsingleton.elim (α := Fin 1) _ _)
  · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) a)
  · exact Fin.elim0 (α := _) (Fin.cast (by decide +kernel) q)

/-- Every choice at the changed kink is one of those. -/
theorem eq_changedGen (γ : kmc.Index 2) : ∃ g, γ = changedGen g := by
  refine ⟨γ (.inl (⟨0, by decide⟩ : Fin 1)), funext fun r => ?_⟩
  obtain rfl := kmc_position r
  rfl

/-- The factorization differential of the changed kink. -/
theorem factorDifferential_changedGen (g : Bool × (Fin 2 ⊕ Fin 2)) :
    kmc.factorDifferential 2 (Finsupp.single (changedGen g) 1) =
      ∑ h : Bool × (Fin 2 ⊕ Fin 2), Finsupp.single (changedGen h)
        (if h.1 = g.1 then resolutionBlocks 2 g.1 (markCopy markA) (markCopy markB) (markCopy markB)
          (markCopy markA) h.2 g.2 else 0) := by
  rw [LinkMarking.factorDifferential_single]
  rw [Finset.sum_eq_single (Sum.inl (⟨0, by decide⟩ : Fin 1))
    (fun r _ hr => absurd (kmc_position r) hr) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_zero fun s _ => if_neg (by rw [kmc_position s]; exact lt_irrefl _)]
  simp only [LinkMarking.genFinset, LinkMarking.dEntry]
  rw [show paritySign 0 = 1 from rfl, one_smul]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hupd : Function.update (changedGen g) (Sum.inl (⟨0, by decide⟩ : Fin 1)) h =
    changedGen h := by
    funext r
    obtain rfl := kmc_position r
    exact Function.update_self _ _ _
  rw [hupd]
  rfl

/-- The differential of the complex of the changed kink: from the oriented resolution to the wide
edge. -/
theorem edgeDifferential_changedGen (g : Bool × (Fin 2 ⊕ Fin 2)) :
    kmc.edgeDifferential 2 (Finsupp.single (changedGen g) 1) =
      ∑ h : Bool × (Fin 2 ⊕ Fin 2), Finsupp.single (changedGen h)
        (if g.1 = false ∧ h.1 = true then chiBlocks 2 g.1 (markCopy markA) (markCopy markB)
          (markCopy markB) (markCopy markA) h.2 g.2 else 0) := by
  rw [LinkMarking.edgeDifferential_single]
  rw [Finset.sum_eq_single (Sum.inl (⟨0, by decide⟩ : Fin 1))
    (fun r _ hr => absurd (kmc_position r) hr) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_zero fun s _ => if_neg (by rw [kmc_position s]; exact lt_irrefl _)]
  simp only [LinkMarking.genFinset, LinkMarking.eEntry]
  rw [Int.negOnePow_zero, Units.val_one, one_smul]
  refine Finset.sum_congr rfl fun h _ => ?_
  have hupd : Function.update (changedGen g) (Sum.inl (⟨0, by decide⟩ : Fin 1)) h =
    changedGen h := by
    funext r
    obtain rfl := kmc_position r
    exact Function.update_self _ _ _
  rw [hupd]
  rfl

/-- The entries of the two maps `χ₁` and `-χ₀` between the resolutions of the kink. -/
def shiftEntry (h g : Bool × (Fin 2 ⊕ Fin 2)) : MvPolynomial kmc.MarkVar ℚ :=
  if h.1 = g.1 then 0
  else (if g.1 then 1 else -1) *
    chiBlocks 2 g.1 (markCopy markA) (markCopy markB) (markCopy markB) (markCopy markA) h.2 g.2

/-- The image of a choice under the map of cohomological degree one. -/
def shiftImage (g : Bool × (Fin 2 ⊕ Fin 2)) : kmc.Chain 2 :=
  ∑ h : Bool × (Fin 2 ⊕ Fin 2), Finsupp.single (changedGen h) (shiftEntry h g)

/-- `χ₁` on the wide edge and `-χ₀` on the oriented resolution, from the kink to the changed one,
each one degree up. -/
def shiftUp : km.Chain 2 →ₗ[ℚ] kmc.Chain 2 :=
  Finsupp.lsum ℚ fun γ =>
    ((LinearMap.id : MvPolynomial kmc.MarkVar ℚ →ₗ[MvPolynomial kmc.MarkVar ℚ]
        _).smulRight (shiftImage (show Bool × (Fin 2 ⊕ Fin 2) from γ (.inl c0)))).restrictScalars
          ℚ ∘ₗ
      (rename markCopy : MvPolynomial km.MarkVar ℚ →ₐ[ℚ] _).toLinearMap

theorem shiftUp_single (g : Bool × (Fin 2 ⊕ Fin 2)) (p : MvPolynomial km.MarkVar ℚ) :
    shiftUp (Finsupp.single (kinkGen g) p) = rename markCopy p • shiftImage g := by
  rw [shiftUp, Finsupp.lsum_single]
  rfl

theorem shiftUp_smul (q : MvPolynomial km.MarkVar ℚ) (v : km.Chain 2) :
    shiftUp (q • v) = rename markCopy q • shiftUp v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [smul_add, map_add, hv, hw]
  | single γ p =>
    obtain ⟨g, rfl⟩ := eq_kinkGen γ
    rw [Finsupp.smul_single, shiftUp_single, shiftUp_single, smul_eq_mul, map_mul, mul_smul]

/-- A sum over the choices at the changed crossing, at one of them. -/
theorem sum_changedGen_apply (F : Bool × (Fin 2 ⊕ Fin 2) → MvPolynomial kmc.MarkVar ℚ)
    (h : Bool × (Fin 2 ⊕ Fin 2)) :
    (∑ h' : Bool × (Fin 2 ⊕ Fin 2), Finsupp.single (changedGen h') (F h') : kmc.Chain 2)
      (changedGen h) = F h := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single h
    (fun h' _ hne => Finsupp.single_eq_of_ne fun e =>
      hne (congrFun e (.inl (⟨0, by decide⟩ : Fin 1))).symm)
    (fun hh => absurd (Finset.mem_univ _) hh), Finsupp.single_eq_same]

/-- The blocks of `χ₀` and `χ₁` commute with those of the two resolutions. -/
theorem chiBlocks_mul {ι : Type} (n : ℕ) (b : Bool) (i₁ i₂ i₃ i₄ : ι) :
    chiBlocks n b i₁ i₂ i₃ i₄ * resolutionBlocks n b i₁ i₂ i₃ i₄ =
      resolutionBlocks n (!b) i₁ i₂ i₃ i₄ * chiBlocks n b i₁ i₂ i₃ i₄ := by
  cases b <;>
    simp [chiBlocks, resolutionBlocks, Matrix.fromBlocks_multiply, chiZeroMatrices_snd_mul,
      chiZeroMatrices_fst_mul, chiOneMatrices_snd_mul, chiOneMatrices_fst_mul]

/-- The map commutes with the factorizations and anticommutes with the differentials of the
complexes. -/
theorem shiftUp_differentials (v : km.Chain 2) :
    kmc.factorDifferential 2 (shiftUp v) = shiftUp (km.factorDifferential 2 v) ∧
      kmc.edgeDifferential 2 (shiftUp v) + shiftUp (km.edgeDifferential 2 v) = 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    refine ⟨by simp only [map_add, hv.1, hw.1], ?_⟩
    simp only [map_add]
    rw [add_add_add_comm, hv.2, hw.2, add_zero]
  | single γ p =>
    obtain ⟨g, rfl⟩ := eq_kinkGen γ
    have hlin : ∀ (F : kmc.Chain 2 →ₗ[MvPolynomial kmc.MarkVar ℚ] kmc.Chain 2) h a,
        F (Finsupp.single (changedGen h) a) = a • F (Finsupp.single (changedGen h) 1) :=
      fun F h a => by rw [← F.map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [← mul_one p, ← smul_eq_mul, ← Finsupp.smul_single, shiftUp_smul,
      (kmc.factorDifferential 2).map_smul, (kmc.edgeDifferential 2).map_smul,
      (km.factorDifferential 2).map_smul, (km.edgeDifferential 2).map_smul, shiftUp_smul,
      shiftUp_smul, ← smul_add]
    refine ⟨congrArg (_ • ·) ?_, ?_⟩
    · rw [shiftUp_single, map_one, one_smul, factorDifferential_kinkGen, shiftImage, map_sum,
        map_sum]
      refine Finsupp.ext fun γ => ?_
      obtain ⟨k, rfl⟩ := eq_changedGen γ
      rw [Finset.sum_congr rfl fun h _ => hlin _ h _]
      simp only [factorDifferential_changedGen, shiftUp_single]
      rw [Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
      simp only [Finsupp.smul_apply, smul_eq_mul, shiftImage, sum_changedGen_apply]
      obtain ⟨b, x⟩ := g
      obtain ⟨b', y⟩ := k
      have hcopy : ∀ c z w, rename markCopy (resolutionBlocks 2 c markA markB markB markA z w) =
          resolutionBlocks 2 c (markCopy markA) (markCopy markB) (markCopy markB) (markCopy markA)
            z w := fun c z w => rename_id_apply _
      have hm := fun b => congrFun (congrFun
        (chiBlocks_mul 2 b (markCopy markA) (markCopy markB) (markCopy markB) (markCopy markA)) y) x
      simp only [Matrix.mul_apply] at hm
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two] at hm
      have h1 := hm false
      have h2 := hm true
      simp only [Bool.not_false, Bool.not_true] at h1 h2
      cases b <;> cases b' <;>
        simp [shiftEntry, Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_two,
          apply_ite (rename markCopy), hcopy]
      · linear_combination h1
      · linear_combination -h2
    · rw [← smul_zero (rename markCopy p)]
      refine congrArg (_ • ·) (Finsupp.ext fun γ => ?_)
      obtain ⟨k, rfl⟩ := eq_changedGen γ
      rw [shiftUp_single, map_one, one_smul, edgeDifferential_kinkGen, shiftImage, map_sum,
        map_sum]
      rw [Finset.sum_congr rfl fun h _ => hlin _ h _]
      simp only [edgeDifferential_changedGen, shiftUp_single]
      rw [Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply]
      simp only [Finsupp.zero_apply, Finsupp.smul_apply, smul_eq_mul, shiftImage,
        sum_changedGen_apply]
      obtain ⟨b, x⟩ := g
      obtain ⟨b', y⟩ := k
      have hcopy : ∀ c z w, rename markCopy (chiBlocks 2 c markA markB markB markA z w) =
          chiBlocks 2 c (markCopy markA) (markCopy markB) (markCopy markB) (markCopy markA) z w :=
        fun c z w => rename_id_apply _
      cases b <;> cases b' <;>
        (simp [shiftEntry, Fintype.sum_prod_type, Fintype.sum_sum_type, Fin.sum_univ_two,
          apply_ite (rename markCopy), hcopy]; try ring)

/-- The kink and the changed one, all of both inside the disc. -/
abbrev changeMatching : DiscMatching kink kinkChanged :=
  ⟨km, kmc, ⊥, ⊥⟩

/-- The degrees of the entries. -/
theorem hasDegree_shiftEntry (h g : Bool × (Fin 2 ⊕ Fin 2)) :
    MatrixFactorization.HasDegree (shiftEntry h g)
      (factorGenDeg 2 false g + -2 - factorGenDeg 2 true h) := by
  obtain ⟨b, x⟩ := g
  obtain ⟨b', y⟩ := h
  cases b <;> cases b'
  all_goals simp only [shiftEntry, chiBlocks, if_true, if_false, Bool.false_eq_true, eq_self,
    Bool.true_eq_false, cond_true, cond_false, one_mul, neg_mul]
  · exact HasDegree.zero _
  · rcases x with x | x <;> rcases y with y | y
    · exact ((hasDegree_chiZeroMatrices_fst 2 _ _ _ _ 0 y x).neg).congr
        (by fin_cases x <;> fin_cases y <;> rfl)
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, neg_zero]
      exact HasDegree.zero _
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, neg_zero]
      exact HasDegree.zero _
    · exact ((hasDegree_chiZeroMatrices_snd 2 _ _ _ _ 0 y x).neg).congr
        (by fin_cases x <;> fin_cases y <;> rfl)
  · rcases x with x | x <;> rcases y with y | y
    · exact (hasDegree_chiOneMatrices_fst 2 _ _ _ _ 0 y x).congr
        (by fin_cases x <;> fin_cases y <;> rfl)
    · simp only [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact HasDegree.zero _
    · simp only [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact HasDegree.zero _
    · exact (hasDegree_chiOneMatrices_snd 2 _ _ _ _ 0 y x).congr
        (by fin_cases x <;> fin_cases y <;> rfl)
  · exact HasDegree.zero _

end KhovanovRozansky.Test

end
