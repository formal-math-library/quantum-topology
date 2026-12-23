/-
The union of nothing and a manifold with one residual coordinate.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyState
import Canon.Lemmas.FieldTheory.BVBFV.ResidualPairing
import Canon.Lemmas.FieldTheoryResults.BVBFV.IntervalFibre
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Nothing beside a piece

A compatible identification of the fields of a manifold with those of nothing and itself is the
identity on the second component.  A fibre integral from one coordinate of each kind to one,
with diagonal entries one, has factor one and keeps the constant term.

## Main results

* `FieldTheoryResults.BVBFV.UnionModel.isCompatibleIdentification_union`
* `FieldTheoryResults.BVBFV.UnionModel.identificationMatrix_union`
* `FieldTheoryResults.BVBFV.UnionModel.isFibreIntegral_unit`, `fibreIntegral_unit_nil`
* `FieldTheoryResults.BVBFV.UnionModel.phase_interval_ne_one`: the phase of the interval is not one.
-/

open scoped Manifold ContDiff
open Module Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV.UnionModel

open _root_.BVBFV _root_.BVBFV.EmptyModel EmptyPieceModel

variable (P : PolarisedManifold 0)

/-- The residual fields of the union as those of nothing and of the piece. -/
def unionMap (g : ℤ) : ResidualFields P g →ₗ[ℝ] PairResidual (emptyPiece 0) P g :=
  LinearMap.inr ℝ _ _

/-- The residual pairing of nothing is zero. -/
theorem isResidualPairing_empty : IsResidualPairing (emptyPiece 0) 0 := by
  refine ⟨fun g h v w => rfl, fun g h _ => rfl, fun p p' x y => rfl, fun q q' x y => rfl,
    fun p q α β => (mul_eq_zero_of_right _ ?_).symm⟩
  unfold PolarisedManifold.wedgeIntegral Manifold.integral
  split_ifs
  · exact finsum_eq_zero_of_forall_eq_zero fun c => (c : Empty).elim
  · rfl

/-- Pulling back along the identity. -/
theorem pullback_piece {q : ℕ}
    (α : (x : P.M) → TangentSpace (𝓡∂ (0 + 1)) x [⋀^Fin q]→L[ℝ] ℝ) :
    Manifold.pullback (𝓡∂ (0 + 1)) (𝓡∂ (0 + 1)) ((emptyGluing P).fold ∘ Sum.inr) α = α :=
  Manifold.pullback_id α

/-- **The union with nothing is compatibly identified with the piece.** -/
theorem isCompatibleIdentification_union
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ} :
    IsCompatibleIdentification (emptyGluing P) 0 b b (unionMap P) := by
  refine ⟨fun g h v w => by simp [pairForm, unionMap], fun g v hv => ⟨rfl, hv⟩,
    fun g v hv => ⟨rfl, hv⟩, fun p α α₁ _ => ⟨@Subsingleton.elim _ (subsingleton_empty p).1 _ _,
      fun _ => ⟨α, α, funext fun x => (x : Empty).elim, (pullback_piece P _).symm, ?_, rfl⟩⟩,
    fun q β β₂ h => ⟨?_, fun h₀ => ⟨β, 0, (h.symm.trans h₀),
      funext fun x => (x : Empty).elim, @Subsingleton.elim _ (subsingleton_empty q).2 _ _, rfl⟩⟩⟩
  · exact Pi.single_eq_same _ _
  · rw [show β₂ = β from Subtype.ext (Subtype.ext (h.trans (pullback_piece P _)))]
    exact Pi.single_eq_same _ _

variable {P} {gf : GaugeFixing P} (c : ResidualBases gf)
  {b₁ : ∀ g h, ResidualFields (emptyPiece 0) g →ₗ[ℝ] ResidualFields (emptyPiece 0) h →ₗ[ℝ] ℝ}
  {b₂ b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual (emptyPiece 0) P g}

/-- **Every compatible identification sends a coordinate of the union to that of the piece**, in
any bases of the piece. -/
theorem identificationMatrix_union_repr
    (h : IsCompatibleIdentification (emptyGluing P) b₁ b₂ b Φ) {gf₁ : GaugeFixing (emptyPiece 0)}
    {gf₂ : GaugeFixing P} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (inA : Bool)
    (p : Fin (0 + 2)) (j : Fin (c.rank p)) (j' : Fin (c₂.rank p)) :
    identificationMatrix c₁ c₂ c Unit Φ (inA, (), ⟨p, j⟩) (inA, (), Sum.inr ⟨p, j'⟩) =
      bif inA then (c₂.basisA p).repr (c.basisA p j) j'
      else (c₂.basisB p).repr (c.basisB p j) j' := by
  obtain ⟨-, -, -, hA, hB⟩ := h
  cases inA
  · have e : componentB P (0 + 1 - (p : ℕ))
        (Φ _ (residualB P (0 + 1 - (p : ℕ)) (c.basisB p j))).2 = c.basisB p j := by
      obtain ⟨β, hβ⟩ := classB_surjective P _ (c.basisB p j)
      rw [← hβ]
      exact (hB _ β β (pullback_piece P _).symm).1
    refine (dif_pos ⟨rfl, rfl⟩).trans ?_
    rw [e, Fin.cast_eq_self]
    rfl
  · have e : componentA P p (Φ _ (residualA P p (c.basisA p j))).2 = c.basisA p j := by
      obtain ⟨α, hα⟩ := classA_surjective P _ (c.basisA p j)
      rw [← hα]
      obtain ⟨α', α₂, -, h₂, e₂, e'⟩ := (hA _ α 0 (funext fun x => (x : Empty).elim)).2
        (funext fun x => (x : Empty).elim)
      rw [e₂, show α₂ = α' from Subtype.ext (Subtype.ext (h₂.trans (pullback_piece P _))), e']
    refine (dif_pos ⟨rfl, rfl⟩).trans ?_
    rw [e, Fin.cast_eq_self]
    rfl

/-- In the same bases the entries on the diagonal are one. -/
theorem identificationMatrix_union (h : IsCompatibleIdentification (emptyGluing P) b₁ b₂ b Φ)
    (inA : Bool) (r : c.gaugeData.Res) :
    identificationMatrix emptyBases c c Unit Φ (inA, (), r) (inA, (), Sum.inr r) = 1 := by
  obtain ⟨p, j⟩ := r
  refine (identificationMatrix_union_repr c h emptyBases c inA p j j).trans ?_
  cases inA <;> simp

section Unit

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 0)) N]
  [IsManifold (𝓡 0) ∞ N] {aPart : Set N} {ρ ρ' : Type} [Fintype ρ] [Fintype ρ']
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {M : Bool × Unit × ρ' → Bool × Unit × ρ → ℝ}

/-- The frame of one coordinate. -/
def unitFrame [Unique ρ] [Unique ρ'] :
    (Bool × Unit × ρ') ⊕ Fin 0 ⊕ Fin 0 ≃ Bool × Unit × ρ :=
  (Equiv.sumEmpty _ _).trans
    ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr (Equiv.ofUnique ρ' ρ)))

omit [Fintype ρ] in
/-- A frame of two coordinates, one even and one odd, with entries `r` and `r⁻¹` has Berezinian
`|r|⁻¹ / |r|`. -/
theorem frameBerezinian_unit [Subsingleton ρ] [Subsingleton ρ'] (s : ρ) (t : ρ')
    (hs : deg s = 0) (ht : deg' t = 0) {r : ℝ}
    (hM : ∀ inA, M (inA, (), t) (inA, (), s) = bif inA then r else r⁻¹)
    {de : Fin 0 → ℤ} {σ : (Bool × Unit × ρ') ⊕ Fin 0 ⊕ Fin 0 ≃ Bool × Unit × ρ}
    (hσ : ∀ x, Even (coordinateDegree deg (σ x)) ↔ Even (frameDegree deg' de x))
    {e f : Fin 0 → Bool × Unit × ρ → ℝ} :
    frameBerezinian deg' de σ M e f = |r|⁻¹ / |r| := by
  let fd := frameDegree (ι := Unit) deg' de
  have v : fd (Sum.inl (false, (), t)) = -2 ∧ fd (Sum.inl (true, (), t)) = 1 := by
    simp [fd, frameDegree, coordinateDegree, ht]
  have hfix : ∀ inA : Bool, σ (Sum.inl (inA, (), t)) = (inA, (), s) := by
    intro inA
    rcases hz : σ (Sum.inl (inA, (), t)) with ⟨b', u', y'⟩
    rw [Subsingleton.elim y' s] at hz ⊢
    have hp := hσ (Sum.inl (inA, (), t))
    rw [hz] at hp
    cases inA <;> cases b' <;>
      first | rfl | simp [frameDegree, coordinateDegree, hs, ht] at hp
  have hall : ∀ y : (Bool × Unit × ρ') ⊕ Fin 0 ⊕ Fin 0,
      y = Sum.inl (false, (), t) ∨ y = Sum.inl (true, (), t) := by
    rintro (⟨bb, u, y⟩ | i | i)
    · rw [Subsingleton.elim y t]; cases bb <;> simp
    · exact i.elim0
    · exact i.elim0
  have hE : ∀ y : {y // Even (fd y)}, y.1 = Sum.inl (false, (), t) := fun y =>
    (hall y.1).resolve_right fun h => by
      have := y.2; rw [h, v.2] at this; simp at this
  have hO : ∀ y : {y // Odd (fd y)}, y.1 = Sum.inl (true, (), t) := fun y =>
    (hall y.1).resolve_left fun h => by
      have := y.2; rw [h, v.1] at this; simp [Int.odd_iff] at this
  have : Subsingleton {y // Even (fd y)} := ⟨fun y z => Subtype.ext ((hE y).trans (hE z).symm)⟩
  have : Subsingleton {y // Odd (fd y)} := ⟨fun y z => Subtype.ext ((hO y).trans (hO z).symm)⟩
  have key : ∀ {α : Type} {i₁ : Fintype α} {i₂ : DecidableEq α} [Subsingleton α]
      (A : Matrix α α ℝ) (l : α) (d : ℝ), A l l = d → @Matrix.det α i₂ i₁ ℝ _ A = d :=
    fun A l d h => (Matrix.det_eq_elem_of_subsingleton A l).trans h
  rw [frameBerezinian,
    key _ ⟨Sum.inl (false, (), t), (by show Even (fd _); rw [v.1]; decide)⟩ r⁻¹,
    key _ ⟨Sum.inl (true, (), t), (by show Odd (fd _); rw [v.2]; decide)⟩ r]
  · rw [abs_inv]
  · simp [hfix, hM]
  · simp [hfix, hM]

/-- **Between one coordinate of each kind the restriction is a fibre integral with factor one.** -/
theorem isFibreIntegral_unit [Unique ρ] [Unique ρ'] (hs : deg default = 0)
    (ht : deg' default = 0) (hM : ∀ inA, M (inA, (), default) (inA, (), default) = 1)
    (hoff : ∀ inA, M (inA, (), default) (!inA, (), default) = 0)
    {F : List (compositeSpace 0 N Unit ρ aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctionals _ StateRing) :
    ∃ L, IsFibreIntegral 0 aPart deg deg' M L F
      (fun l => comap (fibreMap 0 aPart deg deg' (fun i : Fin 0 => i.elim0) (fun i => i.elim0) M) F
        (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) 1 := by
  have hσ : ∀ x, Even (coordinateDegree deg (unitFrame (ρ := ρ) (ρ' := ρ') x)) ↔
      Even (frameDegree deg' (fun i : Fin 0 => i.elim0) x) := by
    rintro (⟨bb, u, r⟩ | i | i)
    · rw [Subsingleton.elim r default]
      cases bb <;>
        simp [unitFrame, Equiv.ofUnique, frameDegree, coordinateDegree, hs, ht,
          Subsingleton.elim (α := ρ) _ default]
    · exact i.elim0
    · exact i.elim0
  refine ⟨_, 0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, unitFrame,
    Matrix.of fun i => i.elim0,
    comap (fibreMap 0 aPart deg deg' (fun i : Fin 0 => i.elim0) (fun i => i.elim0) M) F, rfl,
    fun r => r.elim0, fun r => r.elim0, fun r => r.elim0, ?_, hσ,
    by simp [Fintype.card_eq_zero], fun r => r.elim0, by simp [Matrix.det_isEmpty], comap_mem _ hF,
    fun r => r.elim0, ?_, FreeModel.isSeriesExpectation_noLines _ _ _ _, ?_⟩
  · rw [eq_top_iff, ← (Pi.basisFun ℝ (Bool × Unit × ρ)).span_eq, Submodule.span_le]
    rintro _ ⟨⟨bb, u, r⟩, rfl⟩
    refine Submodule.subset_span (Or.inl (Or.inl ⟨(bb, u, default), funext fun y => ?_⟩))
    obtain ⟨b', u', r'⟩ := y
    obtain rfl : r = default := Subsingleton.elim _ _
    obtain rfl : r' = default := Subsingleton.elim _ _
    by_cases hb : b' = bb
    · subst hb
      simp [hM]
    · obtain rfl : b' = !bb := by cases bb <;> cases b' <;> simp at hb ⊢
      simp [hoff]
  · rw [IntervalWitness.seriesQuadratic_noLines, IntervalWitness.exp_zero, one_mul']
  · rw [frameBerezinian_unit default default hs ht (r := 1)
      (fun inA => by cases inA <;> simp [hM]) hσ]
    simp [gaussianFactor, gaussianNormalisation, Matrix.signature, Matrix.posInertia,
      Matrix.negInertia, Matrix.charpoly, Matrix.det_isEmpty, HahnSeries.single_zero_one]

/-- **With entries `r` and `r⁻¹` a fibre integral between one coordinate of each kind has factor
`|r|⁻¹` and keeps the constant term.** -/
theorem fibreIntegral_unit_nil [Subsingleton ρ] [Subsingleton ρ'] (s : ρ) (t : ρ')
    (hs : deg s = 0) (ht : deg' t = 0) {r : ℝ}
    (hM : ∀ inA, M (inA, (), t) (inA, (), s) = bif inA then r else r⁻¹)
    {F : List (compositeSpace 0 N Unit ρ aPart deg).Point → StateRing}
    {Ψ₀ : List (compositeSpace 0 N Unit ρ' aPart deg').Point → StateRing} {κ₀ : LaurentSeries ℂ}
    (hF : ∃ L, IsFibreIntegral 0 aPart deg deg' M L F Ψ₀ κ₀) :
    κ₀ = HahnSeries.single 0 ((|r|⁻¹ : ℝ) : ℂ) ∧ Ψ₀ [] = F [] := by
  obtain ⟨_, m, de, e, f, σ, q, g, -, -, -, -, -, hσ, -, -, -, -, -, hF, hexp, hκ₀⟩ := hF
  obtain rfl : m = 0 := by
    have := Fintype.card_congr σ
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      show Fintype.card ρ' = 1 from Fintype.card_eq_one_iff.2 ⟨t, fun y => Subsingleton.elim y t⟩,
      show Fintype.card ρ = 1 from Fintype.card_eq_one_iff.2 ⟨s, fun y => Subsingleton.elim y s⟩]
      at this
    simp at this
    omega
  refine ⟨hκ₀.trans ?_, PowerSeries.ext fun K => ?_⟩
  · have h : |r|⁻¹ / |r| = |r|⁻¹ ^ 2 := by rw [div_eq_mul_inv, sq]
    rw [frameBerezinian_unit s t hs ht hM hσ, h, gaussianFactor,
      Real.sqrt_sq (inv_nonneg.2 (abs_nonneg _))]
    simp [gaussianNormalisation, Matrix.signature, Matrix.posInertia,
      Matrix.negInertia, Matrix.charpoly, Matrix.det_isEmpty]
  have hg : g [] = F [] := by
    have e := congrFun hF []
    rw [IntervalWitness.seriesQuadratic_noLines, IntervalWitness.exp_zero, one_mul'] at e
    exact e.symm.trans (by simp [comap, GradedMap.choices])
  rw [(hexp [] K).2, finsum_eq_single _ 0 fun j hj => ?_]
  · simp [hg, hbarMonomial]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    simp [Function.iterate_succ_apply', seriesContraction]

end Unit

section Interval

open IntervalModel IntervalEdge IntervalWitness FreeModel

/-- **A reduction of the interval in the coordinate of one to cohomological residual fields has
one coordinate, `r` times as large on the `A`-side.** -/
theorem exists_reduction_scalar {gf : GaugeFixing (interval ∅)} {c : ResidualBases gf}
    {M : Bool → c.gaugeData.Res → (space 1).Res → ℝ}
    (hR : IsResidualReduction (space 1) (ResidualSpace.ofBases c) M) :
    ∃ (r : ℝ) (j : Fin (c.rank 0)), r ≠ 0 ∧ Subsingleton c.gaugeData.Res ∧
      M true ⟨0, j⟩ (point 1) = r ∧ M false ⟨0, j⟩ (point 1) = r⁻¹ ∧
      c.basisA 0 j = r • (bases 1).basisA 0 (point 1).2 ∧
      c.basisB 0 j = r⁻¹ • (bases 1).basisB 0 (point 1).2 := by
  have e : ∀ p, c.rank p = (bases 1).rank p := fun p => by
    simpa using Fintype.card_congr ((c.basisA p).indexEquiv ((bases 1).basisA p))
  let j : Fin (c.rank 0) := ⟨0, lt_of_lt_of_eq Nat.one_pos (e 0).symm⟩
  have hres : ∀ y : c.gaugeData.Res, y = ⟨0, j⟩ := by
    rintro ⟨p, i⟩
    fin_cases p
    · exact congrArg (Sigma.mk _) (Fin.ext (Nat.lt_one_iff.1 (lt_of_lt_of_eq i.2 (e 0))))
    · exact (show Fin 0 from Fin.cast (e 1) i).elim0
  have : Subsingleton c.gaugeData.Res := ⟨fun y z => (hres y).trans (hres z).symm⟩
  have hsum : ∀ f : c.gaugeData.Res → ℝ, ∑ y, f y = f ⟨0, j⟩ := fun f =>
    Fintype.sum_subsingleton f _
  have h2 : M true ⟨0, j⟩ (point 1) * M false ⟨0, j⟩ (point 1) = 1 :=
    (sum_res 1 _).symm.trans ((hR.2.1 ⟨0, j⟩ ⟨0, j⟩).trans (if_pos rfl))
  refine ⟨_, j, left_ne_zero_of_mul_eq_one h2, this, rfl, eq_inv_of_mul_eq_one_right h2, ?_, ?_⟩
  · set m := M true ⟨0, j⟩ (point 1) with hm
    have h := hR.2.2.2.2.1 0 (fun _ => (1 : ℝ)) (gf.repA 0 (c.basisA 0 j))
      (m • gauge.repA 0 unitClass) (fun y hy => absurd (by rw [hres y]; rfl) hy) fun x w => by
        refine ⟨((hsum _).trans ((one_mul _).trans (wedgeValue_singleton_apply _ _))).symm, ?_⟩
        refine (smul_repA_apply m x w).trans ?_
        refine Eq.trans ?_ (sum_res 1 _).symm
        refine congrArg₂ (· * ·) ?_ (wedgeValue_chi_one x w).symm
        exact ((hsum _).trans (one_mul _)).symm
    exact ((classA_smul m).symm.trans (h.trans (gf.classA_repA 0 _))).symm
  · rw [← eq_inv_of_mul_eq_one_right h2]
    set m := M false ⟨0, j⟩ (point 1) with hm
    let u : (interval ∅).cohomologyB 1 := (bases 1).basisB 0 (point 1).2
    have h := hR.2.2.2.2.2 1 (fun _ => (1 : ℝ)) (gf.repB 1 (c.basisB 0 j))
      (m • gauge.repB 1 u) (fun y hy => absurd (by rw [hres y]; rfl) hy) fun x w => by
        refine ⟨((hsum _).trans ((one_mul _).trans (wedgeValue_singleton_apply _ _))).symm, ?_⟩
        refine Eq.trans ?_ (sum_res 1 _).symm
        refine Eq.trans (b := m * (gauge.repB 1 u).1.1 x w) rfl ?_
        refine congrArg₂ (· * ·) ((hsum _).trans (one_mul _)).symm ?_
        exact (wedgeValue_singleton_apply ((gauge.repB 1 u).1.1 x) w).symm
    exact (((congrArg (m • ·) (gauge.classB_repB 1 u)).symm.trans
      ((((interval ∅).classB 1).map_smul _ _).symm.trans (h.trans (gf.classB_repB 1 _))))).symm

/-- The coordinate of one in the basis `r` times as large is `r⁻¹`. -/
theorem repr_of_eq_smul {ι E : Type} [AddCommGroup E] [Module ℝ E] (b : Basis ι ℝ E) {i : ι}
    {r : ℝ} {v : E} (hr : r ≠ 0) (h : b i = r • v) : b.repr v i = r⁻¹ := by
  rw [show v = r⁻¹ • b i by rw [h, inv_smul_smul₀ hr], map_smul, Basis.repr_self]
  simp

instance : Unique (bases 1).gaugeData.Res :=
  ⟨⟨point 1⟩, fun r => Subsingleton.elim (α := (space 1).Res) r (point 1)⟩

instance : Unique (emptyBases.gaugeData.Res ⊕ (bases 1).gaugeData.Res) :=
  ⟨⟨Sum.inr (point 1)⟩, fun r => match r with
    | .inl e => (show IsEmpty (ResidualSpace.ofBases emptyBases).Res from inferInstance).elim e
    | .inr e => congrArg Sum.inr (Subsingleton.elim (α := (space 1).Res) e (point 1))⟩

/-- The series of the interval is a formal functional. -/
theorem feynmanState_interval_mem :
    feynmanState (freeFamily 0 Unit _) (bases 1).gaugeData (interval ∅).orientation
        (interval ∅).boundaryOrientation ∈ formalFunctionals _ StateRing :=
  feynmanState_mem_formalFunctionals (fun r => (space 1).deg_le r) (feynmanStateConverges _ _ _ _)

/-- The restriction of a formal functional to the coordinate of `a` is formal. -/
theorem scaledRestriction_mem (a : ℝˣ)
    {F : List (compositeSpace 0 (interval ∅).N Unit (space 1).Res (interval ∅).aPart
      (space 1).deg).Point → StateRing}
    (hF : F ∈ formalFunctionals _ StateRing) :
    scaledRestriction a F ∈ formalFunctionals _ StateRing := by
  obtain ⟨h₁, h₂, h₃⟩ := comap_mem (fibreMap 0 (interval ∅).aPart (space 1).deg
    (bases a).gaugeData.deg (fun i : Fin 0 => i.elim0) (fun i => i.elim0)
    (componentMatrix Unit (scaling a))) hF
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩ <;>
    simp only [scaledRestriction, List.map_append, List.map_cons]
  · exact h₁ _ _ (Sum.inl i) v v'
  · exact h₂ _ _ (Sum.inl i) c v
  · exact h₃ _ _ _ _

/-- The torsion factor of the interval in the coordinate of one is the phase. -/
theorem isTorsionFactor_one_unique {κ : LaurentSeries ℂ}
    (h : IsTorsionFactor (bases 1) (Fintype.card Unit) κ) :
    κ = HahnSeries.single 0 (phase 1 1 bettiNone) :=
  isTorsionFactor_space_unique ⟨IntervalModel.gauge, bases 1, scaling 1, scaledRestriction 1 one,
    HahnSeries.single 0 ((|((1 : ℝˣ) : ℝ)|⁻¹ : ℝ) : ℂ), isResidualReduction_scaling 1,
    (by rw [residualAction_space, exp_zero]; exact isFibreIntegral_scaling 1 one_mem),
    (by simpa [HahnSeries.single_zero_one] using h)⟩

/-- The phase of the interval has absolute value `(2π) ^ (-1/4)`, so it is not one. -/
theorem phase_interval_ne_one : phase 1 1 bettiNone ≠ 1 := by
  intro h
  have hn := congrArg norm h
  have e : ∀ w : ℂ, phaseExponent 1 bettiNone w = w := fun w => by
    simp [phaseExponent, Finset.sum_range_succ, bettiNone]
  have e₁ : ‖((2 * Real.pi * 1 : ℝ) : ℂ) ^ (-(1 / 4) : ℂ)‖ = (2 * Real.pi) ^ (-(1 / 4) : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), mul_one]
    norm_num
  have e₂ : ‖(-Complex.I * ((1 : ℝ) : ℂ)) ^ ((1 / 4 : ℝ) : ℂ)‖ = 1 := by
    rw [Complex.norm_cpow_real]
    simp
  rw [phase, e, e, norm_mul, norm_one, e₁,
    show ((1 : ℂ) / 4) = ((1 / 4 : ℝ) : ℂ) by norm_num, e₂, mul_one] at hn
  exact absurd hn (ne_of_lt (Real.rpow_lt_one_of_one_lt_of_neg
    (by linarith [Real.pi_gt_three]) (by norm_num)))

end Interval

end FieldTheoryResults.BVBFV.UnionModel

end
