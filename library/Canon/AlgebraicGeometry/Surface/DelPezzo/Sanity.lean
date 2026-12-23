import Canon.AlgebraicGeometry.Surface.DelPezzo
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

universe u

open CategoryTheory MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

namespace DelPezzoSanity

/-- The one-point space `Spec k` has Krull dimension `0`. -/
theorem topologicalKrullDim_spec_field : topologicalKrullDim (Spec (.of k)) = 0 := by
  change topologicalKrullDim (PrimeSpectrum k) = 0
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    ringKrullDim_eq_zero_of_isField (Field.toIsField k)]

end DelPezzoSanity

open DelPezzoSanity

/-- Non-instance: the point `Spec k`, a Fano variety of dimension `0`, is not a del Pezzo
surface. -/
theorem not_isDelPezzo_spec_field : ¬ IsDelPezzo (𝟙 (Spec (.of k))) := by
  rintro ⟨-, h⟩
  rw [topologicalKrullDim_spec_field] at h
  have h2 : (0 : ℕ) = 2 := by exact_mod_cast h
  omega

/-- Non-instance testing the `IsFano` conjunct: `Spec (k[x, y] × k)` has Krull dimension `2` but
is not integral (`(1, 0) · (0, 1) = 0`), so it is not a del Pezzo surface. -/
theorem not_isDelPezzo_prod (f : Spec (.of (MvPolynomial (Fin 2) k × k)) ⟶ Spec (.of k)) :
    ¬ IsDelPezzo f := by
  rintro ⟨⟨-, -, -, hI, -⟩, -⟩
  have := (affine_isIntegral_iff (.of (MvPolynomial (Fin 2) k × k))).mp hI
  have h0 : ((1, 0) : MvPolynomial (Fin 2) k × k) * (0, 1) = 0 := by simp
  rcases mul_eq_zero.mp h0 with h | h
  · simpa using congrArg Prod.fst h
  · simpa using congrArg Prod.snd h

/-- On a del Pezzo surface every Fano datum has dimension `2`. -/
theorem IsDelPezzo.fanoData_dim [IsIntegral X] [IsLocallyNoetherian X] {f : X ⟶ Spec (.of k)}
    (h : IsDelPezzo f) (F : FanoData f) : F.dim = 2 := by
  have h1 := F.dim_eq
  rw [h.2] at h1
  exact_mod_cast h1.symm

open Classical in
/-- Characterisation, easiest instance: if a canonical divisor is `K = m [C]` for one curve `C`
with `C.K = e`, the degree is `K.K = m e` (the multiplicity `m` counts, and the sign is `+`). -/
theorem isDelPezzoDegree_of_eq_single [IsIntegral X] [IsLocallyNoetherian X]
    {f : X ⟶ Spec (.of k)} (hX : IsDelPezzo f) (Z : X.IdealSheafData) [IsIntegral Z.subscheme]
    [IsLocallyNoetherian Z.subscheme] (m e : ℤ)
    (hK : IsCanonicalDivisor f
      (Function.locallyFinsuppWithin.single (Z.subschemeι (genericPoint Z.subscheme)) m))
    (hZ : Z.IsIntersectionNumber (Z.subschemeι ≫ f)
      (Function.locallyFinsuppWithin.single (Z.subschemeι (genericPoint Z.subscheme)) m) e) :
    IsDelPezzoDegree f (m * e) := by
  refine ⟨hX, _, fun _ ↦ e, hK, fun x hx ↦ ⟨Z, inferInstance, inferInstance, ?_, hZ⟩, ?_⟩
  · by_contra hne
    exact hx (by simp [Function.locallyFinsuppWithin.single_apply, Ne.symm hne])
  · rw [finsum_eq_single _ (Z.subschemeι (genericPoint Z.subscheme))]
    · simp
    · intro x hx
      simp [hx]

/-- Non-instance: the point `Spec k` has no del Pezzo degree (it is not a del Pezzo surface,
although `K = 0` is a canonical divisor of it with `K.K = 0`). -/
theorem not_isDelPezzoDegree_spec_field (d : ℤ) : ¬ IsDelPezzoDegree (𝟙 (Spec (.of k))) d :=
  fun h ↦ not_isDelPezzo_spec_field h.1

section ProjectivePlane

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Test (stated, not proved): the
projective plane `ℙ²_ℚ = Proj ℚ[x₀, x₁, x₂]` is a del Pezzo surface. Unproved for proof difficulty:
it needs `FanoData` on `ℙ²_ℚ` (the rational top form `dx ∧ dy`, its divisor `-K = 3H`, and the
ampleness of `-K`), extending the `ℙ¹` model `ProjLine.fanoDataP1`.
Catalogue: nt-def-del-pezzo-surface. -/
def IsDelPezzoProjectivePlane : Prop :=
  ∀ f : Proj (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ) ⟶ Spec (.of ℚ), IsDelPezzo f

/-- Test (stated, not proved; Poonen §9.4, Thm 9.4.4 with `r = 0`): the projective plane
`ℙ²_ℚ = Proj ℚ[x₀, x₁, x₂]` is a del Pezzo surface of degree `9`. Unproved for proof difficulty:
it needs `FanoData` on `ℙ²_ℚ` as for `IsDelPezzoProjectivePlane`, and the intersection number
`L.K = -3` for a line `L` with the canonical divisor `K = -3[L]`, giving `K.K = 9`.
Catalogue: nt-def-degree-of-a-del-pezzo-surface. -/
def IsDelPezzoDegreeNineProjectivePlane : Prop :=
  ∀ [IsIntegral (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ))]
    [IsLocallyNoetherian (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ))]
    (f : Proj (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ) ⟶ Spec (.of ℚ)),
    IsDelPezzoDegree f 9

end ProjectivePlane

/-- The canonical point is unique once `|-K|` has two distinct members. -/
theorem IsCanonicalPoint.eq [IsIntegral X] [IsLocallyNoetherian X] {f : X ⟶ Spec (.of k)}
    {P Q : X} (hP : IsCanonicalPoint f P) (hQ : IsCanonicalPoint f Q) {K : AlgebraicCycle X ℤ}
    (hK : IsCanonicalDivisor f K) {D D' : AlgebraicCycle X ℤ}
    (hD : D ∈ Scheme.completeLinearSystem (-K)) (hD' : D' ∈ Scheme.completeLinearSystem (-K))
    (hne : D ≠ D') : P = Q :=
  Set.singleton_eq_singleton_iff.mp
    ((hP.2 K hK D hD D' hD' hne).symm.trans (hQ.2 K hK D hD D' hD' hne))

/-- Agreement with `Scheme.IsBasePoint`: once `|-K|` has two distinct members, the canonical point
is a base point of the anticanonical linear system `|-K|`. -/
theorem IsCanonicalPoint.isBasePoint [IsIntegral X] [IsLocallyNoetherian X]
    {f : X ⟶ Spec (.of k)} {P : X} (hP : IsCanonicalPoint f P) {K : AlgebraicCycle X ℤ}
    (hK : IsCanonicalDivisor f K) {D₁ D₂ : AlgebraicCycle X ℤ}
    (hD₁ : D₁ ∈ Scheme.completeLinearSystem (-K)) (hD₂ : D₂ ∈ Scheme.completeLinearSystem (-K))
    (hne : D₁ ≠ D₂) : Scheme.IsBasePoint (Scheme.completeLinearSystem (-K)) P := by
  intro D hD
  by_cases h : D = D₁
  · subst h
    have hm : P ∈ {y | (∃ x, D x ≠ 0 ∧ x ⤳ y) ∧ ∃ x, D₂ x ≠ 0 ∧ x ⤳ y} := by
      rw [hP.2 K hK D hD D₂ hD₂ hne]
      exact Set.mem_singleton P
    exact hm.1
  · have hm : P ∈ {y | (∃ x, D x ≠ 0 ∧ x ⤳ y) ∧ ∃ x, D₁ x ≠ 0 ∧ x ⤳ y} := by
      rw [hP.2 K hK D hD D₁ hD₁ h]
      exact Set.mem_singleton P
    exact hm.1

/-- Non-instance: the point `Spec k` has no canonical point (it is not a del Pezzo surface of
degree `1`; its `|-K| = |0| = {0}` has no two distinct members). -/
theorem not_isCanonicalPoint_spec_field (P : Spec (.of k)) :
    ¬ IsCanonicalPoint (𝟙 (Spec (.of k))) P :=
  fun h ↦ not_isDelPezzoDegree_spec_field 1 h.1

/-- Test (stated, not proved; Poonen §9.4.11): the canonical point of a degree-`1` del Pezzo
surface is `k`-rational, i.e. a closed point with residue field `k` (`f.residueDegree P = 1`), so
`X(k) ≠ ∅`.
Catalogue: nt-def-canonical-point-of-a-degree-1-del-pezzo-surface. -/
def IsCanonicalPointRational : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ Spec (.of k)) (P : X),
    IsCanonicalPoint f P → IsClosed ({P} : Set X) ∧ f.residueDegree P = 1

end AlgebraicGeometry

namespace Projectivization

namespace DelPezzoSanity

/-- A subset of `Fin r` has at most `r` elements. -/
theorem card_le_of_fin {r : ℕ} (s : Finset (Fin r)) : s.card ≤ r := by
  simpa using s.card_le_univ

/-- A vector with a nonzero coordinate is nonzero. -/
theorem ne_zero_of_apply {K : Type*} [Field K] {v : Fin 3 → K} (i : Fin 3) (h : v i ≠ 0) :
    v ≠ 0 :=
  fun hv ↦ h (by simp [hv])

/-- Two vectors with different zero patterns give different points. -/
theorem mk_ne_mk_of_apply {K : Type*} [Field K] {v w : Fin 3 → K} (hv : v ≠ 0) (hw : w ≠ 0)
    (i : Fin 3) (hvi : v i = 0) (hwi : w i ≠ 0) : mk K v hv ≠ mk K w hw := by
  intro h
  obtain ⟨a, ha⟩ := (mk_eq_mk_iff K v w hv hw).mp h
  apply hwi
  have := congrFun ha i
  rw [Units.smul_def, Pi.smul_apply, smul_eq_mul, hvi] at this
  exact (mul_eq_zero.mp this).resolve_left a.ne_zero

/-- A form vanishing at every multiple of `w` vanishes at every representative of `[w]`. -/
theorem forall_mk_eq {K : Type*} [Field K] (F : MvPolynomial (Fin 3) K) (w : Fin 3 → K)
    (hw : w ≠ 0) (h : ∀ a : K, eval (a • w) F = 0) :
    ∀ (v : Fin 3 → K) (hv : v ≠ 0), mk K v hv = mk K w hw → eval v F = 0 := by
  intro v hv hvw
  obtain ⟨a, rfl⟩ := (mk_eq_mk_iff K v w hv hw).mp hvw
  rw [Units.smul_def]
  exact h a

/-- The standard frame `[1:0:0], [0:1:0], [0:0:1], [1:1:1]` of `ℙ²(ℚ)`. -/
noncomputable def frame : Fin 4 → ℙ ℚ (Fin 3 → ℚ) :=
  ![mk ℚ ![1, 0, 0] (ne_zero_of_apply 0 (by simp)), mk ℚ ![0, 1, 0] (ne_zero_of_apply 1 (by simp)),
    mk ℚ ![0, 0, 1] (ne_zero_of_apply 2 (by simp)), mk ℚ ![1, 1, 1] (ne_zero_of_apply 0 (by simp))]

/-- The four points of the frame are distinct. -/
theorem frame_injective : Function.Injective frame := by
  intro i j h
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd h (mk_ne_mk_of_apply _ _ 1 (by simp) (by simp))
  · exact absurd h (mk_ne_mk_of_apply _ _ 2 (by simp) (by simp))
  · exact absurd h (mk_ne_mk_of_apply _ _ 1 (by simp) (by simp))
  · exact absurd h (mk_ne_mk_of_apply _ _ 0 (by simp) (by simp))
  · rfl
  · exact absurd h (mk_ne_mk_of_apply _ _ 2 (by simp) (by simp))
  · exact absurd h (mk_ne_mk_of_apply _ _ 0 (by simp) (by simp))
  · exact absurd h (mk_ne_mk_of_apply _ _ 0 (by simp) (by simp))
  · exact absurd h (mk_ne_mk_of_apply _ _ 1 (by simp) (by simp))
  · rfl
  · exact absurd h (mk_ne_mk_of_apply _ _ 0 (by simp) (by simp))
  · exact absurd h.symm (mk_ne_mk_of_apply _ _ 1 (by simp) (by simp))
  · exact absurd h.symm (mk_ne_mk_of_apply _ _ 0 (by simp) (by simp))
  · exact absurd h.symm (mk_ne_mk_of_apply _ _ 0 (by simp) (by simp))
  · rfl

end DelPezzoSanity

open DelPezzoSanity

/-- For at most two points, general position is distinctness (`Function.Injective`). -/
theorem isInDelPezzoGeneralPosition_fin_two_iff {K : Type*} [Field K]
    (P : Fin 2 → ℙ K (Fin 3 → K)) : IsInDelPezzoGeneralPosition P ↔ Function.Injective P :=
  ⟨And.left, fun h ↦ ⟨h, fun s _ hs ↦ absurd hs (by have := card_le_of_fin s; omega),
    fun s _ hs ↦ absurd hs (by have := card_le_of_fin s; omega),
    fun s _ hs ↦ absurd hs (by have := card_le_of_fin s; omega)⟩⟩

/-- The standard frame `[1:0:0], [0:1:0], [0:0:1], [1:1:1]` is in general position (no
line passes through three of its points). -/
theorem isInDelPezzoGeneralPosition_frame : IsInDelPezzoGeneralPosition frame := by
  refine ⟨frame_injective, fun s F hs hF hF0 hvan ↦ hF0 ?_,
    fun s _ hs ↦ absurd hs (by have := card_le_of_fin s; omega),
    fun s _ hs ↦ absurd hs (by have := card_le_of_fin s; omega)⟩
  have hmem : F ∈ Submodule.span ℚ (Set.range (X : Fin 3 → MvPolynomial (Fin 3) ℚ)) := by
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact (mem_homogeneousSubmodule 1 F).mpr hF
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hmem
  have hsc : sᶜ.card = 1 := by simp [Finset.card_compl, hs]
  obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hsc
  have hs' : s = Finset.univ.erase j := by
    rw [← compl_compl s, hj, Finset.compl_singleton]
  subst hs'
  have key : ∀ i, i ≠ j → ∀ (v : Fin 3 → ℚ) (hv : v ≠ 0), mk ℚ v hv = frame i →
      c 0 * v 0 + c 1 * v 1 + c 2 * v 2 = 0 := fun i hi v hv h ↦ by
    simpa [Fin.sum_univ_three, smul_eval] using
      hvan i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩) v hv h
  have a0 := fun h ↦ key 0 h ![1, 0, 0] (ne_zero_of_apply 0 (by simp)) rfl
  have a1 := fun h ↦ key 1 h ![0, 1, 0] (ne_zero_of_apply 1 (by simp)) rfl
  have a2 := fun h ↦ key 2 h ![0, 0, 1] (ne_zero_of_apply 2 (by simp)) rfl
  have a3 := fun h ↦ key 3 h ![1, 1, 1] (ne_zero_of_apply 0 (by simp)) rfl
  have hc : c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 := by
    fin_cases j <;> simp at a0 a1 a2 a3 <;> exact ⟨by linarith, by linarith, by linarith⟩
  simp [Fin.sum_univ_three, hc.1, hc.2.1, hc.2.2]

/-- Non-instance for (i): `[1:0:0], [0:1:0], [1:1:0]` lie on the line `x₂ = 0`. -/
theorem not_isInDelPezzoGeneralPosition_collinear :
    ¬ IsInDelPezzoGeneralPosition ![mk ℚ ![1, 0, 0] (ne_zero_of_apply 0 (by simp)),
      mk ℚ ![0, 1, 0] (ne_zero_of_apply 1 (by simp)),
      mk ℚ ![1, 1, 0] (ne_zero_of_apply 0 (by simp))] := by
  rintro ⟨-, h, -⟩
  refine h Finset.univ (X 2) (by simp) (isHomogeneous_X ℚ 2) (X_ne_zero 2) fun i _ ↦ ?_
  fin_cases i <;> exact forall_mk_eq _ _ _ fun a ↦ by simp

/-- Non-instance for (ii): `[1:t:t²]` (`t = 0, …, 4`) and `[0:0:1]`, no three collinear, lie on
the conic `x₀x₂ = x₁²`. -/
theorem not_isInDelPezzoGeneralPosition_conic :
    ¬ IsInDelPezzoGeneralPosition ![mk ℚ ![1, 0, 0] (ne_zero_of_apply 0 (by simp)),
      mk ℚ ![1, 1, 1] (ne_zero_of_apply 0 (by simp)),
      mk ℚ ![1, 2, 4] (ne_zero_of_apply 0 (by simp)),
      mk ℚ ![1, 3, 9] (ne_zero_of_apply 0 (by simp)),
      mk ℚ ![1, 4, 16] (ne_zero_of_apply 0 (by simp)),
      mk ℚ ![0, 0, 1] (ne_zero_of_apply 2 (by simp))] := by
  rintro ⟨-, -, h, -⟩
  refine h Finset.univ (X 0 * X 2 - X 1 * X 1) (by simp)
    (((isHomogeneous_X ℚ 0).mul (isHomogeneous_X ℚ 2)).sub
      ((isHomogeneous_X ℚ 1).mul (isHomogeneous_X ℚ 1)))
    (fun h0 ↦ by simpa using congrArg (eval ![1, 0, 1]) h0) fun i _ ↦ ?_
  fin_cases i <;> exact forall_mk_eq _ _ _ fun a ↦ by simp <;> ring

end Projectivization

