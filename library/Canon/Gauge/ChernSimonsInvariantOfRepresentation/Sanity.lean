/-
Tests of the Chern–Simons invariant of a representation.
-/
import Canon.Gauge.ChernSimons.Sanity
import Canon.Gauge.ChernSimons.Witnesses.FourfoldQuotient
import Canon.Gauge.ChernSimonsInvariantOfRepresentation
import Canon.Gauge.HolonomyRepresentation.Sanity
import Canon.Lemmas.Gauge.ChernSimons.Classes
import Canon.Lemmas.Gauge.ChernSimons.GaugeInteger
import Canon.Lemmas.Gauge.ChernSimons.InvariantUnique
import Canon.Lemmas.Gauge.ChernSimons.TrivialConnection
import Canon.Lemmas.Gauge.Holonomy.PathOrderedExp

/-!
# Tests of the Chern–Simons invariant of a representation

* The trivial representation has the invariant `0`; conjugate representations have the same
  invariants; on a closed connected manifold of dimension three every `SU(2)`-representation has
  exactly one, which does not depend on the connection or on the base point and changes sign with
  the orientation.
* The values: `0` alone on a simply connected manifold; exactly `1/2` for the holonomy of the
  Maurer–Cartan form on real projective three-space; exactly `1/4` on its quotient by `i`, and
  `-1/4` for the opposite orientation.
* Every invariant is the class of the functional of a flat connection.
* On real projective three-space some representation has the invariant `1/2` or `-1/2`, which is
  not zero, and lacks the invariant `0` of the trivial representation; for the trivial group
  `SU(1)` the class `1/2` is no invariant.
-/

noncomputable section

namespace Gauge.ChernSimonsInvariantOfRepresentationSanity

set_option maxSynthPendingDepth 3

open scoped Manifold ContDiff Matrix.Norms.L2Operator

/-- Conjugation by `1` does nothing to a homomorphism. -/
theorem conj_one_comp {Γ G : Type*} [Group Γ] [Group G] (ρ : Γ →* G) :
    (MulAut.conj (1 : G)).toMonoidHom.comp ρ = ρ :=
  MonoidHom.ext fun x => by simp

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] {n : ℕ}

/-- The functional of the trivial connection is zero. -/
theorem chernSimons_trivial_eq_zero (o : Manifold.Orientation I M)
    (G : Submonoid (Matrix (Fin n) (Fin n) ℂ)) :
    chernSimons o (Connection.trivial I M G) = 0 := by
  have h : chernSimons.form (Connection.trivial I M G) = fun x => 0 :=
    funext (Connection.csFormOf_trivial (traceCLM n) (2 / 3))
  unfold chernSimons
  rw [h]
  unfold Manifold.integral
  split_ifs
  · exact mul_eq_zero_of_right _ (finsum_eq_zero_of_forall_eq_zero fun c =>
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun y _ => smul_zero _)
  · exact mul_zero _

/-- The trivial representation has the invariant `0`. -/
theorem isChernSimonsInvariant_one (o : Manifold.Orientation I M) (x₀ : M) :
    IsChernSimonsInvariant o
      (1 : FundamentalGroup M x₀ →* Matrix.specialUnitaryGroup (Fin n) ℂ) 0 := by
  refine ⟨Connection.trivial I M _, 1, ConnectionSanity.isFlat_trivial, ?_, ?_⟩
  · intro γ hγ
    simpa using HolonomyRepresentationSanity.hasHolonomyAlong_trivial hγ
  · simp [chernSimons_trivial_eq_zero]

/-- Conjugate representations have the same invariants. -/
theorem isChernSimonsInvariant_conj_iff (o : Manifold.Orientation I M) {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.specialUnitaryGroup (Fin n) ℂ)
    (h : Matrix.specialUnitaryGroup (Fin n) ℂ) (c : AddCircle (1 : ℝ)) :
    IsChernSimonsInvariant o ((MulAut.conj h).toMonoidHom.comp ρ) c ↔
      IsChernSimonsInvariant o ρ c := by
  constructor
  · rintro ⟨A, g, hA, hg, hc⟩
    refine ⟨A, g * h, hA, ?_, hc⟩
    rwa [← MonoidHom.comp_assoc, show (MulAut.conj g).toMonoidHom.comp
      (MulAut.conj h).toMonoidHom = (MulAut.conj (g * h)).toMonoidHom from
        MonoidHom.ext fun x => by simp [mul_assoc]] at hg
  · rintro ⟨A, g, hA, hg, hc⟩
    refine ⟨A, g * h⁻¹, hA, ?_, hc⟩
    rwa [← MonoidHom.comp_assoc, show (MulAut.conj (g * h⁻¹)).toMonoidHom.comp
      (MulAut.conj h).toMonoidHom = (MulAut.conj g).toMonoidHom from
        MonoidHom.ext fun x => by simp [mul_assoc]]

/-- An invariant is the class of a value of the functional on a flat connection. -/
theorem exists_isFlat_coe_re_chernSimons_eq {o : Manifold.Orientation I M} {x₀ : M}
    {ρ : FundamentalGroup M x₀ →* Matrix.specialUnitaryGroup (Fin n) ℂ} {c : AddCircle (1 : ℝ)}
    (h : IsChernSimonsInvariant o ρ c) :
    ∃ A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ), A.IsFlat ∧
      (((chernSimons o A).re : ℝ) : AddCircle (1 : ℝ)) = c := by
  obtain ⟨A, -, hA, -, hc⟩ := h
  exact ⟨A, hA, hc⟩

/-- For the trivial group `SU(1)` the class `1/2` is no invariant. -/
theorem not_isChernSimonsInvariant_half (o : Manifold.Orientation I M) {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.specialUnitaryGroup (Fin 1) ℂ) :
    ¬ IsChernSimonsInvariant o ρ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  rintro ⟨A, g, -, -, hc⟩
  have hA : A = Connection.trivial I M _ := by
    obtain ⟨f, hs, hm⟩ := A
    have : f = 0 := by
      funext x
      refine ContinuousAlternatingMap.ext fun v => ?_
      obtain ⟨-, htr⟩ := (mem_lieAlgebra_specialUnitaryGroup_iff _).1 (hm x v)
      ext i j
      rw [Matrix.trace_fin_one] at htr
      fin_cases i; fin_cases j
      simpa using htr
    subst this
    rfl
  rw [hA, chernSimons_trivial_eq_zero] at hc
  exact coe_one_half_ne_zero (by simpa using hc.symm)

/-- **The normalisation of Hikami and Kirillov**: their number `(1/4) ∫_M Tr (…)` divided by
`2 π²` gives the invariant; equivalently their numbers are read modulo `2 π²`, and their
difference `-4 π² ∫ β α'` becomes the difference `-2 ∫ β α'` of invariants. -/
theorem isChernSimonsInvariant_iff_quarter (o : Manifold.Orientation I M) {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.specialUnitaryGroup (Fin n) ℂ) (c : AddCircle (1 : ℝ)) :
    IsChernSimonsInvariant o ρ c ↔
      ∃ (A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ))
        (g : Matrix.specialUnitaryGroup (Fin n) ℂ),
        A.IsFlat ∧ A.HasHolonomy x₀ ((MulAut.conj g).toMonoidHom.comp ρ) ∧
          ((((1 / 4 : ℂ) * Manifold.integral I o (chernSimons.form A)).re /
            (2 * Real.pi ^ 2) : ℝ) : AddCircle (1 : ℝ)) = c := by
  have h : ∀ A : Connection I M (Matrix.specialUnitaryGroup (Fin n) ℂ),
      (chernSimons o A).re =
        ((1 / 4 : ℂ) * Manifold.integral I o (chernSimons.form A)).re / (2 * Real.pi ^ 2) := by
    intro A
    have e : (1 / (8 * (Real.pi : ℂ) ^ 2) : ℂ) = ((1 / (8 * Real.pi ^ 2) : ℝ) : ℂ) := by
      push_cast; ring
    have e4 : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
    unfold chernSimons
    rw [e, e4, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  unfold IsChernSimonsInvariant
  simp only [h]

end General

/-- On a closed connected manifold of dimension three every `SU(2)`-representation has an
invariant. -/
theorem exists_isChernSimonsInvariant {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ c, IsChernSimonsInvariant o ρ c := by
  obtain ⟨A, hA, hρ⟩ := HolonomyRepresentationSanity.exists_isFlat_hasHolonomy (I := 𝓡 3)
    (by simp) x₀ ρ
  refine ⟨_, A, 1, hA, ?_, rfl⟩
  rwa [conj_one_comp]

section Closed

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- **Independence of the choices.**  A representation of a closed connected manifold of
dimension three in `SU(2)` has exactly one invariant, whatever connection and conjugating element
realise it. -/
theorem existsUnique_isChernSimonsInvariant (o : Manifold.Orientation (𝓡 3) M) {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃! c, IsChernSimonsInvariant o ρ c :=
  existsUnique_isChernSimonsInvariant_su2 o ρ

/-- On a simply connected closed manifold the invariant is `0`. -/
theorem isChernSimonsInvariant_iff_eq_zero [SimplyConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) (c : AddCircle (1 : ℝ)) :
    IsChernSimonsInvariant o ρ c ↔ c = 0 := by
  have hρ : ρ = 1 := MonoidHom.ext fun x => by
    have : x = 1 := Subsingleton.elim _ _
    rw [this, map_one]
    rfl
  subst hρ
  exact ⟨fun h => (existsUnique_isChernSimonsInvariant o _).unique h
    (isChernSimonsInvariant_one o x₀), fun h => h ▸ isChernSimonsInvariant_one o x₀⟩

/-- The base point may be moved along any path. -/
theorem isChernSimonsInvariant_of_path (o : Manifold.Orientation (𝓡 3) M) {x₀ x₁ : M}
    (γ : Path x₀ x₁) (ρ : FundamentalGroup M x₁ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (c : AddCircle (1 : ℝ)) :
    IsChernSimonsInvariant o
      (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom) c ↔
      IsChernSimonsInvariant o ρ c := by
  suffices h : ∀ c, IsChernSimonsInvariant o
      (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom) c →
      IsChernSimonsInvariant o ρ c by
    refine ⟨h c, fun hc => ?_⟩
    obtain ⟨c', hc', -⟩ := existsUnique_isChernSimonsInvariant o
      (ρ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).toMonoidHom)
    rwa [(existsUnique_isChernSimonsInvariant o ρ).unique hc (h c' hc')]
  rintro c ⟨A, g, hA, hg, hc⟩
  obtain ⟨τ, hτ⟩ := exists_isTransport A hA
  have hx := hτ.holonomyHom_eq_hasHolonomy hA hg
  refine ⟨A, (τ.toFun γ)⁻¹ * g, hA, ?_, hc⟩
  suffices h : τ.holonomyHom x₁ = (MulAut.conj ((τ.toFun γ)⁻¹ * g)).toMonoidHom.comp ρ from
    h ▸ hτ.hasHolonomy hA x₁
  refine MonoidHom.ext fun b => ?_
  obtain ⟨a, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).surjective b
  have ha : τ.holonomyHom x₁ (FundamentalGroup.fundamentalGroupMulEquivOfPath γ a) =
      (τ.toFun γ)⁻¹ * τ.holonomyHom x₀ a * τ.toFun γ := by
    induction a using Quotient.inductionOn with
    | _ p =>
      change (τ.toFun (γ.symm.trans (p.trans γ)))⁻¹ = _ * (τ.toFun p)⁻¹ * _
      rw [τ.map_trans, τ.map_trans, τ.toFun_symm]
      group
  rw [ha, hx]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

omit [ConnectedSpace M] in
/-- **The opposite orientation**: the invariant of `-M` is the negative of that of `M`. -/
theorem isChernSimonsInvariant_neg (o : Manifold.Orientation (𝓡 3) M) {x₀ : M}
    (ρ : FundamentalGroup M x₀ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) (c : AddCircle (1 : ℝ)) :
    IsChernSimonsInvariant (-o) ρ c ↔ IsChernSimonsInvariant o ρ (-c) :=
  isChernSimonsInvariant_neg_orientation_iff o ρ c

end Closed

section Values

open MaurerCartan Manifold3.SphereQuotient

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- **The value one half exactly.**  The holonomy of the Maurer–Cartan form of real projective
three-space has the invariant `1/2` and no other, for both orientations. -/
theorem isChernSimonsInvariant_projectiveSpace_iff
    (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup))
    {x₀ : Manifold3.SphereQuotient Quaternion.signSubgroup}
    {ρ : FundamentalGroup (Manifold3.SphereQuotient Quaternion.signSubgroup) x₀ →*
      Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hρ : (quotientForm Quaternion.signSubgroup).HasHolonomy x₀ ρ) (c : AddCircle (1 : ℝ)) :
    IsChernSimonsInvariant o ρ c ↔ c = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  have h : IsChernSimonsInvariant o ρ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
    refine ⟨_, 1, isFlat_quotientForm _, by rwa [conj_one_comp], ?_⟩
    rcases chernSimons_quotientForm_signSubgroup o with h | h <;>
      rw [h, coe_eq_coe_iff_exists_int]
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  exact ⟨fun hc => (existsUnique_isChernSimonsInvariant o ρ).unique hc h, fun hc => hc ▸ h⟩

/-- **The value one quarter exactly.**  On the lens space of order four that is the quotient of
the unit quaternions by `i`, oriented by the form, the holonomy of the Maurer–Cartan form has the
invariant `1/4` and no other; so the sign and the factor of the functional are visible. -/
theorem isChernSimonsInvariant_fourfold_iff
    {x₀ : Manifold3.SphereQuotient fourfoldSubgroup}
    {ρ : FundamentalGroup (Manifold3.SphereQuotient fourfoldSubgroup) x₀ →*
      Matrix.specialUnitaryGroup (Fin 2) ℂ}
    (hρ : (quotientForm fourfoldSubgroup).HasHolonomy x₀ ρ) (c : AddCircle (1 : ℝ)) :
    IsChernSimonsInvariant fourfoldOrientation ρ c ↔ c = ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) := by
  constructor
  · rintro ⟨A, g, hA, hg, rfl⟩
    exact coe_re_chernSimons_of_hasHolonomy_conj hρ hA hg
  · rintro rfl
    refine ⟨_, 1, isFlat_quotientForm _, by rwa [conj_one_comp], ?_⟩
    rw [chernSimons_fourfoldOrientation]
    norm_num

/-- There is such a representation, its invariant `1/4` differs from `-1/4`, and for the opposite
orientation the invariant is `-1/4`. -/
theorem exists_isChernSimonsInvariant_quarter :
    ∃ (x₀ : Manifold3.SphereQuotient fourfoldSubgroup)
      (ρ : FundamentalGroup (Manifold3.SphereQuotient fourfoldSubgroup) x₀ →*
        Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (quotientForm fourfoldSubgroup).HasHolonomy x₀ ρ ∧
      IsChernSimonsInvariant fourfoldOrientation ρ ((1 / 4 : ℝ) : AddCircle (1 : ℝ)) ∧
      ¬ IsChernSimonsInvariant fourfoldOrientation ρ ((-(1 / 4) : ℝ) : AddCircle (1 : ℝ)) ∧
      IsChernSimonsInvariant (-fourfoldOrientation) ρ ((-(1 / 4) : ℝ) : AddCircle (1 : ℝ)) := by
  obtain ⟨ρ, hρ⟩ := HolonomyRepresentationSanity.exists_hasHolonomy _
    (isFlat_quotientForm fourfoldSubgroup)
    (Manifold3.SphereQuotient.mk fourfoldSubgroup ⟨1, by simp⟩)
  refine ⟨_, ρ, hρ, (isChernSimonsInvariant_fourfold_iff hρ _).2 rfl, fun h => ?_, ?_⟩
  · have h1 := (isChernSimonsInvariant_fourfold_iff hρ _).1 h
    rw [coe_eq_coe_iff_exists_int] at h1
    obtain ⟨d, hd⟩ := h1
    have h2 : ((2 * d : ℤ) : ℝ) = 1 := by push_cast; linarith
    norm_cast at h2
    omega
  · rw [isChernSimonsInvariant_neg, ← AddCircle.coe_neg, neg_neg]
    exact (isChernSimonsInvariant_fourfold_iff hρ _).2 rfl

end Values

/-- On real projective three-space some representation has the invariant `1/2` for a suitable
orientation, and this class is not zero. -/
theorem exists_isChernSimonsInvariant_half :
    ∃ (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup))
      (x₀ : Manifold3.SphereQuotient Quaternion.signSubgroup)
      (ρ : FundamentalGroup (Manifold3.SphereQuotient Quaternion.signSubgroup) x₀ →*
        Matrix.specialUnitaryGroup (Fin 2) ℂ),
      IsChernSimonsInvariant o ρ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ∧
        ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := by
  obtain ⟨o, A, -, hA, hv⟩ := exists_isFlat_chernSimons_projectiveSpace_eq_half
  obtain ⟨ρ, hρ⟩ := HolonomyRepresentationSanity.exists_hasHolonomy A hA
    (Manifold3.SphereQuotient.mk Quaternion.signSubgroup ⟨1, by simp⟩)
  refine ⟨o, _, ρ, ⟨A, 1, hA, by rwa [conj_one_comp], ?_⟩, coe_one_half_ne_zero⟩
  rw [hv]
  norm_num

section ProjectiveSpace

open Manifold3.SphereQuotient Quaternion Set
open scoped Quaternion

attribute [local instance] Quaternion.fact_finrank_eq_three_add_one

/-- Real projective three-space. -/
abbrev ProjThree : Type :=
  Manifold3.SphereQuotient Quaternion.signSubgroup

/-- The quaternion `i`. -/
def quatI : ℍ[ℝ] :=
  ⟨0, 1, 0, 0⟩

/-- The coordinates of `quatI`. -/
theorem quatI_coords : quatI.re = 0 ∧ quatI.imI = 1 ∧ quatI.imJ = 0 ∧ quatI.imK = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The half great circle through `i`, as a point of the sphere of quaternions. -/
def halfCircle : ℝ → Metric.sphere (0 : ℍ[ℝ]) 1 :=
  Set.codRestrict
    (fun t => Real.cos (Real.pi * t) • (1 : ℍ[ℝ]) +
      Real.sin (Real.pi * t) • quatI)
    (Metric.sphere (0 : ℍ[ℝ]) 1) fun t => by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, sq, one_pow,
        ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp [quatI_coords]

/-- The half great circle is smooth. -/
theorem contMDiff_halfCircle : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ halfCircle := by
  refine ContMDiff.codRestrict_sphere (ContDiff.contMDiff ?_) _
  fun_prop

/-- The image of the half great circle: a loop of real projective three-space at the class
of `1`. -/
def halfTurnLoop : Path (mk signSubgroup 1) (mk signSubgroup 1) where
  toFun t := mk signSubgroup (halfCircle t)
  continuous_toFun :=
    (continuous_mk signSubgroup).comp (contMDiff_halfCircle.continuous.comp continuous_subtype_val)
  source' := by
    congr 1
    exact Subtype.ext (by ext <;> simp [halfCircle])
  target' := mk_signSubgroup_eq_mk_iff.2 (Or.inr (Subtype.ext (by ext <;> simp [halfCircle])))

/-- The loop is smooth on the unit interval. -/
theorem contMDiffOn_halfTurnLoop :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 3) ∞ halfTurnLoop.extend (Icc 0 1) := by
  refine (((isLocalDiffeomorph_mk signSubgroup).contMDiff.of_le (by simp)).comp
    contMDiff_halfCircle).contMDiffOn.congr fun t ht => ?_
  rw [halfTurnLoop.extend_apply ht]
  rfl

/-- The class of the loop is not trivial: its lift from `1` ends at `-1`. -/
theorem mk_halfTurnLoop_ne_one :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk halfTurnLoop) ≠ 1 := by
  intro h
  have hc := isCoveringMap_mk signSubgroup
  let c : Path (halfCircle 0) (halfCircle 1) :=
    { toFun := fun t => halfCircle t
      continuous_toFun := contMDiff_halfCircle.continuous.comp continuous_subtype_val
      source' := rfl
      target' := rfl }
  have h0 : halfCircle 0 = 1 := Subtype.ext (by ext <;> simp [halfCircle])
  have h1 : halfCircle 1 = -1 := Subtype.ext (by ext <;> simp [halfCircle])
  have hh : halfTurnLoop.Homotopic (Path.refl _) := Path.Homotopic.Quotient.eq.1 h
  have := hc.liftPath_apply_one_eq_of_homotopicRel hh (halfCircle 0) rfl
    (congrArg (mk signSubgroup) h0).symm
  have hl := (hc.eq_liftPath_iff' (γ := halfTurnLoop.toContinuousMap) (e := halfCircle 0) rfl).2
    (show mk signSubgroup ∘ c.toContinuousMap =
      halfTurnLoop.toContinuousMap ∧ c.toContinuousMap 0 = halfCircle 0 from ⟨rfl, rfl⟩)
  have hr : hc.liftPath (Path.refl (mk signSubgroup 1)).toContinuousMap (halfCircle 0)
      (congrArg (mk signSubgroup) h0).symm = ContinuousMap.const _ (halfCircle 0) :=
    hc.liftPath_const _
  rw [← hl, hr] at this
  exact neg_one_ne_one_sphere (h1.symm.trans (this.trans h0))

/-- Every class of loops at the class of `1` is trivial or that of the half turn. -/
theorem eq_one_or_eq_halfTurn (c : FundamentalGroup ProjThree (mk signSubgroup 1)) :
    c = 1 ∨ c = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk halfTurnLoop) := by
  have hcard : Nat.card (FundamentalGroup ProjThree (mk signSubgroup 1)) = 2 :=
    card_fundamentalGroup_signSubgroup _
  by_contra hc
  push Not at hc
  obtain ⟨a, b, hab, hu⟩ := Nat.card_eq_two_iff.1 hcard
  have ha : ∀ x : FundamentalGroup ProjThree (mk signSubgroup 1), x = a ∨ x = b := fun x => by
    simpa using (Set.ext_iff.1 hu x).2 (Set.mem_univ x)
  have h2 := mk_halfTurnLoop_ne_one
  rcases ha 1 with h1 | h1 <;> rcases ha c with h3 | h3 <;>
    rcases ha (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk halfTurnLoop)) with h4 | h4 <;>
    simp_all

/-- **The holonomy matters**: on real projective three-space some representation does not have
the invariant `0`, which the trivial one has. -/
theorem exists_not_isChernSimonsInvariant_zero :
    ∃ (o : Manifold.Orientation (𝓡 3) (Manifold3.SphereQuotient Quaternion.signSubgroup))
      (x₀ : Manifold3.SphereQuotient Quaternion.signSubgroup)
      (ρ : FundamentalGroup (Manifold3.SphereQuotient Quaternion.signSubgroup) x₀ →*
        Matrix.specialUnitaryGroup (Fin 2) ℂ),
      ¬ IsChernSimonsInvariant o ρ (0 : AddCircle (1 : ℝ)) := by
  obtain ⟨o, A, -, hA, hv⟩ := exists_isFlat_chernSimons_projectiveSpace_eq_half
  obtain ⟨τ, hτ⟩ := exists_isTransport A hA
  refine ⟨o, mk signSubgroup 1, τ.holonomyHom _, ?_⟩
  rintro ⟨A', g, hA', hg, hc⟩
  obtain ⟨τ', hτ'⟩ := exists_isTransport A' hA'
  let γ₁ := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk halfTurnLoop)
  have hloop : τ'.holonomyHom _ γ₁ = g * τ.holonomyHom _ γ₁ * g⁻¹ := by
    have h := Subtype.ext ((hτ'.hasHolonomy hA' _ halfTurnLoop contMDiffOn_halfTurnLoop).unique
      (hg halfTurnLoop contMDiffOn_halfTurnLoop))
    exact inv_injective ((map_inv _ γ₁).symm.trans (h.trans
      (map_inv ((MulAut.conj g).toMonoidHom.comp (τ.holonomyHom _)) γ₁)))
  have hconj : ∀ γ, τ'.holonomyHom _ γ = (g⁻¹)⁻¹ * τ.holonomyHom _ γ * g⁻¹ := fun γ => by
    rcases eq_one_or_eq_halfTurn γ with h | h
    · rw [h, map_one, map_one]
      group
    · rw [h, hloop, inv_inv]
  have : PathConnectedSpace ProjThree := pathConnectedSpace_of_boundaryless (I := 𝓡 3)
  obtain ⟨k, hk⟩ := (hτ.gaugeEquivalent_iff hA hA' hτ' _).2 ⟨g⁻¹, hconj⟩
  obtain ⟨d, hd⟩ := exists_int_chernSimons_of_carries specialUnitaryGroup_le_mker_det o hA hA' k hk
  rw [hd, hv] at hc
  simp only [Complex.add_re, Complex.intCast_re] at hc
  have h0 : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [← hc, coe_eq_coe_iff_exists_int]
    exact ⟨d, by norm_num⟩
  exact coe_one_half_ne_zero h0

end ProjectiveSpace

end Gauge.ChernSimonsInvariantOfRepresentationSanity

end
