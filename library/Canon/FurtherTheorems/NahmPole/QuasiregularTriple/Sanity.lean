/-
Tests for compact groups of unitary matrices, quasiregular triples and commutants.
-/
import Canon.Gauge.PrincipalTriple.Sanity
import Canon.FurtherTheorems.NahmPole.QuasiregularTriple
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Tests for quasiregular triples

* A compact simple group, `U(n)` and the trivial group are compact groups of unitary matrices; the
  cone over `SU(2)` and `SU(2)` times half an irrational line of a torus are not.  Such a group is
  compact and contains the inverses of its elements.
* Principal triples of compact simple groups are quasiregular.  In `SU(n)`, `n ≥ 2`, there are no
  others, so the standard triple in the corner of `SU(3)` is not quasiregular; in `Sp(3)` there are.
* The zero triple is quasiregular only for a group with Lie algebra zero, and `U(n)`, `n ≥ 1`, has
  no quasiregular triples.
* In a compact group a triple is quasiregular exactly when its commutant is finite.
* The commutant of a quasiregular triple in `SU(n)` consists of scalars, that of the zero triple is
  the whole group, and the commutant of the corner triple in `SU(3)` is infinite.  Its Lie algebra
  is the centraliser of the triple.
-/

namespace FurtherTheorems.NahmPole.QuasiregularTripleSanity

open Matrix Gauge Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ}

/-! ### Groups -/

/-- A compact simple group is a compact group. -/
theorem isCompactUnitaryGroup_of_simple (h : IsCompactSimpleUnitaryGroup G) :
    IsCompactUnitaryGroup G :=
  ⟨h.mem_unitaryGroup, h.isClosed⟩

/-- `U(n)` is a compact group. -/
theorem isCompactUnitaryGroup_unitaryGroup : IsCompactUnitaryGroup (unitaryGroup n ℂ) where
  mem_unitaryGroup _ hg := hg
  isClosed := isClosed_unitary

/-- The trivial group is a compact group, although not a simple one. -/
theorem isCompactUnitaryGroup_bot :
    IsCompactUnitaryGroup (⊥ : Submonoid (Matrix n n ℂ)) ∧
      ¬ IsCompactSimpleUnitaryGroup (⊥ : Submonoid (Matrix n n ℂ)) := by
  refine ⟨⟨fun g hg => ?_, ?_⟩, PrincipalTripleSanity.not_isCompactSimpleUnitaryGroup_bot⟩
  · rw [Submonoid.mem_bot.1 hg]
    exact one_mem _
  · simp

/-- A compact group of unitary matrices is compact. -/
theorem isCompact_of_isCompactUnitaryGroup (h : IsCompactUnitaryGroup G) :
    IsCompact (G : Set (Matrix n n ℂ)) :=
  Gauge.isCompact_unitaryGroup.of_isClosed_subset h.isClosed h.mem_unitaryGroup

/-- It contains the inverses of its elements. -/
theorem exists_inv_mem (h : IsCompactUnitaryGroup G) {g : Matrix n n ℂ} (hg : g ∈ G) :
    ∃ k ∈ G, k * g = 1 ∧ g * k = 1 :=
  exists_inv_mem_of_isCompact (fun g hg => isUnit_of_mem_unitaryGroup (h.mem_unitaryGroup g hg))
    (isCompact_of_isCompactUnitaryGroup h) hg

/-- The cone over `SU(2)` is closed, but not unitary. -/
theorem not_isCompactUnitaryGroup_cone : ¬ IsCompactUnitaryGroup specialUnitaryCone := fun h =>
  not_isUnit_zero (isUnit_of_mem_unitaryGroup (h.mem_unitaryGroup 0 zero_mem_specialUnitaryCone))

/-- `SU(2)` times half an irrational line of a torus is unitary, but not closed. -/
theorem not_isCompactUnitaryGroup_halfLineExtension :
    ¬ IsCompactUnitaryGroup halfLineExtension := fun h =>
  not_isClosed_halfLineExtension h.isClosed

/-- In a compact group of matrices with Lie algebra zero the identity is isolated: the logarithms of
elements that tend to it would have a limiting direction, which lies in the Lie algebra. -/
theorem eventually_eq_one (hU : ∀ g ∈ G, IsUnit g) (hG : IsCompact (G : Set (Matrix n n ℂ)))
    (h : ∀ X ∈ lieAlgebra G, X = 0) : ∀ᶠ g in 𝓝 1, g ∈ G → g = 1 := by
  by_contra hne
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ _
  have hexp : HasStrictFDerivAt (NormedSpace.exp : Matrix n n ℂ → Matrix n n ℂ)
      (ContinuousLinearEquiv.refl ℝ (Matrix n n ℂ) : Matrix n n ℂ →L[ℝ] Matrix n n ℂ) 0 :=
    hasStrictFDerivAt_exp_zero
  set L := hexp.localInverse with hL
  have h0 : NormedSpace.exp (0 : Matrix n n ℂ) = 1 := NormedSpace.exp_zero
  have hLt : Tendsto L (𝓝 1) (𝓝 0) := h0 ▸ hexp.localInverse_tendsto
  have hLr : ∀ᶠ g in 𝓝 1, NormedSpace.exp (L g) = g := h0 ▸ hexp.eventually_right_inverse
  have hbot : (𝓝 (1 : Matrix n n ℂ) ⊓ 𝓟 {g | g ∈ G ∧ g ≠ 1}).NeBot := by
    refine inf_principal_neBot_iff.2 fun s hs => ?_
    by_contra hemp
    refine hne (mem_of_superset hs fun g hg hgG => ?_)
    by_contra hg1
    exact hemp ⟨g, hg, hgG, hg1⟩
  set u := Ultrafilter.of (𝓝 (1 : Matrix n n ℂ) ⊓ 𝓟 {g | g ∈ G ∧ g ≠ 1}) with hu
  have hu1 : (u : Filter (Matrix n n ℂ)) ≤ 𝓝 1 := (Ultrafilter.of_le _).trans inf_le_left
  have hu2 : ∀ᶠ g in u, g ∈ G ∧ g ≠ 1 :=
    (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self _)
  have hpos : ∀ᶠ g in u, 0 < ‖L g‖ := by
    filter_upwards [hu2, hu1 hLr] with g hg hr
    refine norm_pos_iff.2 fun h1 => hg.2 ?_
    rw [← hr, h1, h0]
  -- the limiting direction
  have : ProperSpace (Matrix n n ℂ) := FiniteDimensional.proper_real _
  obtain ⟨Z, hZ, hZu⟩ := (isCompact_sphere (0 : Matrix n n ℂ) 1).ultrafilter_le_nhds'
    (u.map fun g => ‖L g‖⁻¹ • L g) (Ultrafilter.mem_map.2 (hpos.mono fun g hg => by
      simp [norm_smul, inv_mul_cancel₀ hg.ne']))
  have hx : Tendsto (fun g => ‖L g‖⁻¹) u atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
      ⟨by simpa using (hLt.norm.mono_left hu1), hpos⟩)
  have key : ∀ r : ℝ, 0 ≤ r → NormedSpace.exp (r • Z) ∈ G := fun r hr => by
    have h1 : Tendsto (fun g => (⌊r * ‖L g‖⁻¹⌋₊ / ‖L g‖⁻¹ : ℝ) • ‖L g‖⁻¹ • L g) u (𝓝 (r • Z)) :=
      ((tendsto_nat_floor_mul_div_atTop hr).comp hx).smul hZu
    have h2 := ((NormedSpace.exp_continuous (𝔸 := Matrix n n ℂ)).tendsto (r • Z)).comp h1
    refine hG.isClosed.mem_of_tendsto h2 ?_
    filter_upwards [hu2, hu1 hLr, hpos] with g hg hr hp
    have h3 : (⌊r * ‖L g‖⁻¹⌋₊ / ‖L g‖⁻¹ : ℝ) • ‖L g‖⁻¹ • L g = ⌊r * ‖L g‖⁻¹⌋₊ • L g := by
      rw [smul_smul, div_mul_cancel₀ _ (inv_ne_zero hp.ne'), Nat.cast_smul_eq_nsmul]
    simp only [Function.comp_apply, h3, Matrix.exp_nsmul, hr]
    exact pow_mem hg.1 _
  have hZ0 : Z = 0 := h Z fun r => by
    rcases le_total 0 r with hr | hr
    · exact key r hr
    · obtain ⟨k, hk, hk1, -⟩ := exists_inv_mem_of_isCompact hU hG (key (-r) (neg_nonneg.2 hr))
      have h4 : NormedSpace.exp ((-r) • Z) * NormedSpace.exp (r • Z) = 1 := by
        rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl Z).smul_left _).smul_right _),
          ← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero]
      rwa [left_inv_eq_right_inv hk1 h4] at hk
  simp [hZ0] at hZ

/-- A compact group of matrices is finite exactly when its Lie algebra is zero. -/
theorem finite_iff_lieAlgebra_eq_zero (hU : ∀ g ∈ G, IsUnit g)
    (hG : IsCompact (G : Set (Matrix n n ℂ))) :
    (G : Set (Matrix n n ℂ)).Finite ↔ ∀ X ∈ lieAlgebra G, X = 0 := by
  refine ⟨fun hf X hX => ?_, fun h => ?_⟩
  · have hd := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
    have hc : Continuous fun r : ℝ => NormedSpace.exp (r • X) :=
      continuous_iff_continuousAt.2 fun r => (hasDerivAt_exp_smul_const (𝕂 := ℝ) X r).continuousAt
    rw [show (fun r : ℝ => NormedSpace.exp (r • X)) = fun _ => NormedSpace.exp ((0 : ℝ) • X) from
      funext fun r => isPreconnected_univ.constant_of_mapsTo hf.isDiscrete
        hc.continuousOn (fun r _ => hX r) trivial trivial] at hd
    simpa using hd.unique (hasDerivAt_const 0 _)
  · by_contra hf
    obtain ⟨g, hg, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hf hG subset_rfl
    obtain ⟨k, hk, hkg, hgk⟩ := exists_inv_mem_of_isCompact hU hG hg
    have h1 : Tendsto (k * ·) (𝓝 g) (𝓝 1) := hkg ▸ (continuous_const_mul k).tendsto g
    obtain ⟨x, ⟨hx, hxG⟩, hx1⟩ := ((accPt_iff_frequently.1 hacc).and_eventually
      (h1.eventually (eventually_eq_one hU hG h))).exists
    exact hx (by rw [← one_mul x, ← hgk, mul_assoc, hx1 (mul_mem hk hxG), mul_one])

/-! ### Triples -/

/-- A principal triple of a compact simple group is quasiregular. -/
theorem isQuasiregularTriple_of_isPrincipalTriple (hG : IsCompactSimpleUnitaryGroup G)
    (h : IsPrincipalTriple G t) : IsQuasiregularTriple G t :=
  ⟨h.1, h.2.1, fun _ hX hc => PrincipalTripleSanity.eq_zero_of_commute hG h hX hc⟩

/-- In `SU(n)`, `n ≥ 2`, a triple is quasiregular exactly when it is principal. -/
theorem isQuasiregularTriple_specialUnitaryGroup_iff [Nontrivial n] :
    IsQuasiregularTriple (specialUnitaryGroup n ℂ) t ↔
      IsPrincipalTriple (specialUnitaryGroup n ℂ) t := by
  refine ⟨fun h => ?_, isQuasiregularTriple_of_isPrincipalTriple
    PrincipalTripleSanity.isCompactSimpleUnitaryGroup_specialUnitaryGroup⟩
  have hsk : ∀ a, (t a)ᴴ = -t a := fun a =>
    ((mem_lieAlgebra_specialUnitaryGroup_iff _).1 (h.1 a)).1
  refine PrincipalTripleSanity.isPrincipalTriple_specialUnitaryGroup_iff.2 ⟨⟨hsk, h.2.1⟩,
    fun W hW => ?_⟩
  obtain ⟨P, hP, hPs, hPc, hPW⟩ :=
    FurtherTheory.PrincipalTriple.exists_projection hsk (W := W) hW
  -- the traceless part of `i P` is in the Lie algebra and commutes with the triple
  set c : ℂ := P.trace / Fintype.card n with hc
  have hcard : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have htr : star P.trace = P.trace := by
    rw [← trace_conjTranspose, hPs]
  have h0 : Complex.I • (P - c • 1) = 0 := by
    refine h.2.2 _ ((mem_lieAlgebra_specialUnitaryGroup_iff _).2 ⟨?_, ?_⟩) fun a => ?_
    · have hcs : star c = c := by
        rw [hc, star_div₀, htr, star_natCast]
      rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hPs, hcs]
      simp
    · rw [trace_smul, trace_sub, trace_smul, trace_one, hc, smul_eq_mul, smul_eq_mul,
        div_mul_cancel₀ _ hcard, sub_self, mul_zero]
    · simp [mul_sub, sub_mul, hPc a]
  have h1 : P = c • 1 := sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left Complex.I_ne_zero)
  by_cases hc0 : c = 0
  · refine Or.inl ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
    have h2 := (hPW v).1 hv
    rw [h1, hc0, zero_smul, zero_mulVec] at h2
    exact h2.symm
  · refine Or.inr (eq_top_iff.2 fun v _ => (hPW v).2 ?_)
    have h2 : c * c = c := by
      obtain ⟨i⟩ : Nonempty n := inferInstance
      simpa [h1] using congrFun (congrFun hP i) i
    rw [h1, mul_left_cancel₀ hc0 (h2.trans (mul_one c).symm), one_smul, one_mulVec]

/-- The standard triple of `SU(2)` is quasiregular. -/
theorem isQuasiregularTriple_standardTriple :
    IsQuasiregularTriple (specialUnitaryGroup (Fin 2) ℂ) PrincipalTripleSanity.standardTriple :=
  isQuasiregularTriple_specialUnitaryGroup_iff.2
    PrincipalTripleSanity.isPrincipalTriple_standardTriple

/-- The zero triple of `SU(2)` is not. -/
theorem not_isQuasiregularTriple_zero :
    ¬ IsQuasiregularTriple (specialUnitaryGroup (Fin 2) ℂ) 0 := fun h =>
  PrincipalTripleSanity.not_isPrincipalTriple_zero
    (isQuasiregularTriple_specialUnitaryGroup_iff.1 h)

/-- The standard triple in the corner of `SU(3)` is not quasiregular. -/
theorem not_isQuasiregularTriple_cornerTriple :
    ¬ IsQuasiregularTriple (specialUnitaryGroup (Fin 3) ℂ) PrincipalTripleSanity.cornerTriple :=
  fun h => PrincipalTripleSanity.not_isPrincipalTriple_cornerTriple
    (isQuasiregularTriple_specialUnitaryGroup_iff.1 h)

/-- In `Sp(3)` there is a quasiregular triple that is not principal. -/
theorem exists_isQuasiregularTriple_not_isPrincipalTriple
    {G : Submonoid (Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℂ)}
    (hG : G = symplecticGroup (Fin 3) ℂ ⊓ unitaryGroup (Fin 3 ⊕ Fin 3) ℂ) :
    ∃ t, IsQuasiregularTriple G t ∧ ¬ IsPrincipalTriple G t := by
  obtain ⟨t, h1, h2, h3, h4⟩ :=
    PrincipalTripleSanity.exists_commutant_eq_zero_not_isPrincipalTriple hG
  exact ⟨t, ⟨h1, h2, h3⟩, h4⟩

/-- The zero triple is quasiregular exactly for the groups with Lie algebra zero. -/
theorem isQuasiregularTriple_zero_iff :
    IsQuasiregularTriple G 0 ↔ ∀ X ∈ lieAlgebra G, X = 0 :=
  ⟨fun h X hX => h.2.2 X hX fun a => by simp, fun h => ⟨fun a r => by simp, by simp,
    fun X hX _ => h X hX⟩⟩

/-- `U(n)`, `n ≥ 1`, has no quasiregular triples: the multiples of `i` commute with everything. -/
theorem not_isQuasiregularTriple_unitaryGroup [Nonempty n] :
    ¬ IsQuasiregularTriple (unitaryGroup n ℂ) t := fun h => by
  have h0 : (Complex.I • 1 : Matrix n n ℂ) ∈ lieAlgebra (unitaryGroup n ℂ) := fun r => by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
      conjTranspose_smul, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_I,
      neg_smul, smul_neg, Matrix.exp_neg, star_trivial]
    exact nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp _))
  have h1 : (Complex.I • 1 : Matrix n n ℂ) = 0 := h.2.2 _ h0 fun a => by simp
  exact one_ne_zero ((smul_eq_zero.1 h1).resolve_left Complex.I_ne_zero)

/-! ### Commutants -/

/-- The elements of the commutant. -/
theorem mem_commutant_iff {g : Matrix n n ℂ} :
    g ∈ commutant G t ↔ g ∈ G ∧ ∀ a, t a * g = g * t a := by
  simp [commutant, Submonoid.mem_inf, Submonoid.mem_centralizer_iff]

/-- The commutant of the zero triple is the whole group. -/
theorem commutant_zero : commutant G 0 = G := by
  ext g
  simp [mem_commutant_iff]

/-- The commutant of a compact group is a compact group. -/
theorem isCompactUnitaryGroup_commutant (h : IsCompactUnitaryGroup G) :
    IsCompactUnitaryGroup (commutant G t) where
  mem_unitaryGroup g hg := h.mem_unitaryGroup g (mem_commutant_iff.1 hg).1
  isClosed := by
    have h1 : (commutant G t : Set (Matrix n n ℂ)) =
        (G : Set (Matrix n n ℂ)) ∩ ⋂ a, {g | t a * g = g * t a} := by
      ext g
      simp [mem_commutant_iff]
    rw [h1]
    exact h.isClosed.inter (isClosed_iInter fun a => isClosed_eq (by fun_prop) (by fun_prop))

/-- Its Lie algebra is the centraliser of the triple in the Lie algebra. -/
theorem mem_lieAlgebra_commutant_iff {X : Matrix n n ℂ} :
    X ∈ lieAlgebra (commutant G t) ↔ X ∈ lieAlgebra G ∧ ∀ a, t a * X = X * t a := by
  refine ⟨fun h => ⟨fun r => (mem_commutant_iff.1 (h r)).1, fun a => ?_⟩, fun h r =>
    mem_commutant_iff.2 ⟨h.1 r, fun a => ?_⟩⟩
  · have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
    have h2 := (h1.const_mul (t a)).unique ((h1.mul_const (t a)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun r => (mem_commutant_iff.1 (h r)).2 a))
    simpa using h2
  · exact (((show Commute (t a) X from h.2 a).smul_right r).exp_right).eq

/-- For a compact group, a triple with the relations of `su(2)` is quasiregular exactly when its
commutant is a finite group. -/
theorem isQuasiregularTriple_iff_finite_commutant (h : IsCompactUnitaryGroup G)
    (ht : ∀ a, t a ∈ lieAlgebra G) (h₁ : t 0 * t 1 - t 1 * t 0 = t 2)
    (h₂ : t 1 * t 2 - t 2 * t 1 = t 0) (h₃ : t 2 * t 0 - t 0 * t 2 = t 1) :
    IsQuasiregularTriple G t ↔ (commutant G t : Set (Matrix n n ℂ)).Finite := by
  have hC := isCompactUnitaryGroup_commutant (t := t) h
  rw [finite_iff_lieAlgebra_eq_zero
    (fun g hg => isUnit_of_mem_unitaryGroup (hC.mem_unitaryGroup g hg))
    (isCompact_of_isCompactUnitaryGroup hC)]
  simp only [mem_lieAlgebra_commutant_iff, and_imp]
  exact ⟨fun h => h.2.2, fun h => ⟨ht, ⟨h₁, h₂, h₃⟩, h⟩⟩

/-- The commutant of a quasiregular triple in `SU(n)` is the centre. -/
theorem mem_commutant_specialUnitaryGroup_iff [Nontrivial n]
    (h : IsQuasiregularTriple (specialUnitaryGroup n ℂ) t) {g : Matrix n n ℂ} :
    g ∈ commutant (specialUnitaryGroup n ℂ) t ↔ ∃ z : ℂ, z ^ Fintype.card n = 1 ∧ g = z • 1 := by
  rw [mem_commutant_iff]
  constructor
  · rintro ⟨hg, hc⟩
    obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue (Matrix.toLin' g)
    have hW : ∀ a, ∀ w ∈ Module.End.eigenspace (Matrix.toLin' g) z,
        t a *ᵥ w ∈ Module.End.eigenspace (Matrix.toLin' g) z := fun a w hw => by
      rw [Module.End.mem_eigenspace_iff, toLin'_apply] at hw ⊢
      rw [mulVec_mulVec, ← hc, ← mulVec_mulVec, hw, mulVec_smul]
    have h1 := ((PrincipalTripleSanity.isPrincipalTriple_specialUnitaryGroup_iff.1
      (isQuasiregularTriple_specialUnitaryGroup_iff.1 h)).2 _ hW).resolve_left hz
    have h2 : g = z • 1 := Matrix.ext_of_mulVec_single fun i => by
      have h3 : Pi.single i 1 ∈ Module.End.eigenspace (Matrix.toLin' g) z := h1 ▸ Submodule.mem_top
      rw [Module.End.mem_eigenspace_iff, toLin'_apply] at h3
      rw [h3, smul_mulVec, one_mulVec]
    refine ⟨z, ?_, h2⟩
    have h3 := (mem_specialUnitaryGroup_iff.1 hg).2
    rwa [h2, det_smul, det_one, mul_one] at h3
  · rintro ⟨z, hz, rfl⟩
    refine ⟨mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩, fun a => by simp⟩
    · have h1 : ‖z‖ = 1 := by
        have := congrArg norm hz
        rw [norm_pow, norm_one] at this
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) Fintype.card_ne_zero).1 this
      rw [mem_unitaryGroup_iff', star_smul, star_one, smul_mul_smul_comm, mul_one,
        Complex.star_def, Complex.conj_mul', h1]
      simp
    · rw [det_smul, det_one, mul_one, hz]

/-- The commutant of the standard triple in `SU(2)` has the elements `1` and `-1`. -/
theorem commutant_standardTriple :
    (commutant (specialUnitaryGroup (Fin 2) ℂ) PrincipalTripleSanity.standardTriple :
      Set (Matrix (Fin 2) (Fin 2) ℂ)) = {1, -1} := by
  ext g
  rw [SetLike.mem_coe, mem_commutant_specialUnitaryGroup_iff isQuasiregularTriple_standardTriple]
  simp only [Fintype.card_fin, sq_eq_one_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨z, rfl | rfl, rfl⟩ <;> simp
  · rintro (rfl | rfl)
    exacts [⟨1, by simp⟩, ⟨-1, by simp⟩]

/-- The commutant of the corner triple in `SU(3)` is infinite. -/
theorem infinite_commutant_cornerTriple :
    (commutant (specialUnitaryGroup (Fin 3) ℂ) PrincipalTripleSanity.cornerTriple :
      Set (Matrix (Fin 3) (Fin 3) ℂ)).Infinite := by
  let f : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun r =>
    diagonal ![Complex.exp (r * Complex.I), Complex.exp (r * Complex.I),
      Complex.exp (-(r + r) * Complex.I)]
  refine Set.infinite_of_injOn_mapsTo (f := f) (s := Set.Ioo 0 1) (fun r hr s hs h => ?_)
    (fun r _ => mem_commutant_iff.2 ⟨mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩, fun a => ?_⟩)
    (Set.Ioo_infinite one_pos)
  · have h1 := congrFun (congrFun h 0) 0
    simp only [f, diagonal_apply_eq, cons_val_zero] at h1
    have h2 := Complex.exp_inj_of_neg_pi_lt_of_le_pi (x := r * Complex.I) (y := s * Complex.I)
      (by simp; linarith [Real.pi_pos, hr.1]) (by simp; linarith [Real.pi_gt_three, hr.2])
      (by simp; linarith [Real.pi_pos, hs.1]) (by simp; linarith [Real.pi_gt_three, hs.2]) h1
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h2)
  · rw [mem_unitaryGroup_iff']
    simp only [f, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    rw [← diagonal_one]
    congr 1
    ext i
    fin_cases i <;> simp [← Complex.exp_conj, ← Complex.exp_add]
  · simp only [f, det_diagonal, Fin.prod_univ_three, cons_val_zero, cons_val_one, cons_val]
    rw [← Complex.exp_add, ← Complex.exp_add]
    ring_nf
    simp
  · ext i j
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      simp [f, PrincipalTripleSanity.cornerTriple, mul_comm]

end

end FurtherTheorems.NahmPole.QuasiregularTripleSanity
