/-
Plücker points of subspaces over a field.
-/
import Canon.Lemmas.AlgebraicGeometry.Grassmannian.Point
import Canon.Lemmas.ClassicalLanglands.Schubert.Cone.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Plücker points over a field

A subspace of codimension `d` of `k^ι` is the kernel of a `d × ι` matrix with a non-zero maximal
minor, and the vector of these minors, indexed by the columns `J : Fin d → ι`, is its Plücker
point.  The Plücker points form a closed set, closed also after asking stability under an
endomorphism.

## Main definitions

* `Grassmannian.pluckerPoint`: the Plücker point of a subspace.
* `Grassmannian.pluckerImage`: the Plücker points of the subspaces stable under an endomorphism.

## Main results

* `Grassmannian.pluckerPoint_eq`: it is computed by any presenting matrix.
* `Grassmannian.mem_iff_of_presents`: the subspace is cut out by its coordinates.
* `Grassmannian.isClosed_pluckerImage`: the Plücker points of stable subspaces form a closed set.
* `Grassmannian.isClosed_pluckerImage_between`: also between two fixed subspaces.
-/

open Matrix MvPolynomial

namespace Grassmannian

variable {k : Type*} [Field k] {ι : Type*} [Fintype ι] {d : ℕ}

attribute [local instance] AffineVariety.zariskiTopology AffineVariety.projectiveTopology

/-- The vector of maximal minors of a matrix. -/
def minors (M : Matrix (Fin d) ι k) : (Fin d → ι) → k := fun J => (M.submatrix id J).det

omit [Fintype ι] in
/-- Multiplying a matrix by a square matrix multiplies its minors by the determinant. -/
theorem minors_mul (g : Matrix (Fin d) (Fin d) k) (M : Matrix (Fin d) ι k) :
    minors (g * M) = g.det • minors M := by
  funext J
  rw [minors, Matrix.submatrix_mul _ _ id id J Function.bijective_id, Matrix.submatrix_id_id,
    Matrix.det_mul]
  rfl

/-- The minors of a presenting matrix do not all vanish. -/
theorem Presents.minors_ne_zero {M : Matrix (Fin d) ι k} {W : Submodule k (ι → k)}
    (h : Presents M W) : minors M ≠ 0 := by
  obtain ⟨J, hJ⟩ := h.exists_isUnit_minor
  exact fun he => hJ.ne_zero (congr_fun he J)

/-- A subspace of codimension `d` is presented by a matrix. -/
theorem exists_presents {W : Submodule k (ι → k)}
    (hW : Module.finrank k ((ι → k) ⧸ W) = d) : ∃ M : Matrix (Fin d) ι k, Presents M W := by
  classical
  let e : ((ι → k) ⧸ W) ≃ₗ[k] (Fin d → k) :=
    (Module.finBasisOfFinrankEq k _ hW).equivFun
  let f : (ι → k) →ₗ[k] (Fin d → k) := e.toLinearMap.comp W.mkQ
  set M := LinearMap.toMatrix' f with hM
  have hMf : M.mulVecLin = f := by rw [hM, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']
  have hker : W = LinearMap.ker M.mulVecLin := by
    rw [hMf, LinearEquiv.ker_comp, Submodule.ker_mkQ]
  refine ⟨M, ⟨?_, hker⟩⟩
  -- some columns form a basis
  have hspan : Submodule.span k (Set.range M.col) = ⊤ := by
    rw [← Matrix.range_mulVecLin, hMf, LinearMap.range_comp, Submodule.range_mkQ,
      Submodule.map_top, LinearEquiv.range]
  obtain ⟨s, hs, hspan', hli⟩ := exists_linearIndependent k (Set.range M.col)
  have hb : Submodule.span k (Set.range ((↑) : s → Fin d → k)) = ⊤ := by
    rw [Subtype.range_coe, hspan', hspan]
  let b : Module.Basis s k (Fin d → k) := Module.Basis.mk hli hb.ge
  have : Finite s := Module.Finite.finite_basis b
  have := Fintype.ofFinite s
  have hcard : Fintype.card s = d := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_pi, Fintype.card_fin]
  let σ : Fin d ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  choose J hJ using fun a : Fin d => hs (σ a).2
  refine ⟨J, isUnit_iff_ne_zero.2 fun h0 => ?_⟩
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  refine hv (funext fun a => Fintype.linearIndependent_iff.1 (hli.comp σ σ.injective) v ?_ a)
  funext c
  rw [← congr_fun hv0 c]
  simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Matrix.submatrix_apply, id]
  exact Finset.sum_congr rfl fun a _ => by rw [← hJ a, Matrix.col_apply, mul_comm]

omit [Fintype ι] in
/-- The cofactor expansion behind Cramer's rule: the minors with one column replaced. -/
theorem minors_update [DecidableEq ι] (M : Matrix (Fin d) ι k) (J : Fin d → ι) (i : ι)
    (a : Fin d) :
    minors M (Function.update J a i) = ((M.submatrix id J).updateCol a (fun c => M c i)).det := by
  rw [minors]
  congr 1
  ext c b
  rcases eq_or_ne b a with rfl | hb <;> simp [*]

/-- Membership in a subspace is linear in its Plücker coordinates. -/
theorem mem_iff_of_presents [DecidableEq ι] {M : Matrix (Fin d) ι k}
    {W : Submodule k (ι → k)} (h : Presents M W) (v : ι → k) :
    v ∈ W ↔ ∀ J a, ∑ i, v i * minors M (Function.update J a i) = 0 := by
  have key : ∀ J a, ∑ i, v i * minors M (Function.update J a i) =
      (M.submatrix id J).cramer (M *ᵥ v) a := by
    intro J a
    have hv : M *ᵥ v = ∑ i, v i • fun c => M c i := by
      ext c; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hv, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul, minors_update]
  simp only [key]
  rw [h.eq_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  refine ⟨fun hv J a => by rw [hv, map_zero]; rfl, fun hv => ?_⟩
  obtain ⟨J, hJ⟩ := h.exists_isUnit_minor
  have hc : (M.submatrix id J).cramer (M *ᵥ v) = 0 := funext fun a => hv J a
  have h2 := Matrix.mulVec_cramer (M.submatrix id J) (M *ᵥ v)
  rw [hc, Matrix.mulVec_zero] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_left hJ.ne_zero

variable (d) in
open Classical in
/-- The Plücker point of a subspace of codimension `d`, a fixed point for other subspaces. -/
noncomputable def pluckerPoint [Nonempty (Fin d → ι)]
    (W : Submodule k (ι → k)) : Projectivization k ((Fin d → ι) → k) :=
  if h : ∃ M : Matrix (Fin d) ι k, Presents M W then
    Projectivization.mk k (minors h.choose) h.choose_spec.minors_ne_zero
  else Projectivization.mk k (fun _ => 1) fun h => one_ne_zero (congr_fun h (Classical.arbitrary _))

variable [Nonempty (Fin d → ι)]

/-- The Plücker point is computed by any presenting matrix. -/
theorem pluckerPoint_eq {M : Matrix (Fin d) ι k} {W : Submodule k (ι → k)} (h : Presents M W) :
    pluckerPoint d W = Projectivization.mk k (minors M) h.minors_ne_zero := by
  have hex : ∃ M : Matrix (Fin d) ι k, Presents M W := ⟨M, h⟩
  rw [pluckerPoint, dif_pos hex, Projectivization.mk_eq_mk_iff']
  obtain ⟨g, -, hg⟩ := h.exists_eq_mul hex.choose_spec
  exact ⟨g.det, by rw [← minors_mul, ← hg]⟩

/-- The representative of a Plücker point is a multiple of the minors of a presenting matrix. -/
theorem exists_rep_pluckerPoint {M : Matrix (Fin d) ι k} {W : Submodule k (ι → k)}
    (h : Presents M W) : ∃ a : kˣ, (pluckerPoint d W).rep = a • minors M := by
  rw [pluckerPoint_eq h]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep k (minors M) h.minors_ne_zero
  exact ⟨a, ha.symm⟩

/-- The subspace is read off its Plücker point. -/
theorem mem_iff_pluckerPoint [DecidableEq ι] {W : Submodule k (ι → k)}
    (hW : Module.finrank k ((ι → k) ⧸ W) = d) (v : ι → k) :
    v ∈ W ↔ ∀ J a, ∑ i, v i * (pluckerPoint d W).rep (Function.update J a i) = 0 := by
  obtain ⟨M, hM⟩ := exists_presents hW
  obtain ⟨c, hc⟩ := exists_rep_pluckerPoint hM
  rw [mem_iff_of_presents hM, hc]
  refine forall₂_congr fun J a => ?_
  have : ∀ i, v i * (c • minors M) (Function.update J a i) =
      (c : k) * (v i * minors M (Function.update J a i)) := fun i => by
    rw [Pi.smul_apply, Units.smul_def, smul_eq_mul]; ring
  simp only [this, ← Finset.mul_sum, Units.mul_right_eq_zero]

/-- The Plücker point determines the subspace. -/
theorem pluckerPoint_inj {W W' : Submodule k (ι → k)}
    (hW : Module.finrank k ((ι → k) ⧸ W) = d) (hW' : Module.finrank k ((ι → k) ⧸ W') = d)
    (h : pluckerPoint d W = pluckerPoint d W') : W = W' := by
  classical
  ext v
  rw [mem_iff_pluckerPoint hW, mem_iff_pluckerPoint hW', h]

variable (d) in
/-- The Plücker points of the subspaces of codimension `d` stable under an endomorphism. -/
def pluckerImage (T : (ι → k) →ₗ[k] (ι → k)) : Set (Projectivization k ((Fin d → ι) → k)) :=
  pluckerPoint d '' {W | Module.finrank k ((ι → k) ⧸ W) = d ∧ W ≤ W.comap T}

section Closed

variable [DecidableEq ι]

/-- The quadratic expressions that vanish when the subspace of a vector is stable. -/
noncomputable def stableForm (T : (ι → k) →ₗ[k] (ι → k)) (J : Fin d → ι) (i : ι)
    (J' : Fin d → ι) (a : Fin d) : MvPolynomial (Fin d → ι) k :=
  X J * ∑ l, C (T (Pi.single i 1) l) * X (Function.update J' a l) -
    ∑ b, X (Function.update J b i) * ∑ l, C (T (Pi.single (J b) 1) l) * X (Function.update J' a l)

/-- A matrix whose chosen columns form the identity, from coordinates. -/
def coordinateMatrix (p : (Fin d → ι) → k) (J : Fin d → ι) : Matrix (Fin d) ι k :=
  Matrix.of fun a i => (p J)⁻¹ * p (Function.update J a i)

/-- The Plücker relations that a vector of minors satisfies. -/
def PluckerRelations (p : (Fin d → ι) → k) : Prop :=
  (∀ J a b, a ≠ b → p (Function.update J a (J b)) = 0) ∧
    ∀ J J', p J ^ d * p J' =
      p J * (Matrix.of fun a b => p (Function.update J a (J' b)) : Matrix (Fin d) (Fin d) k).det

omit [Fintype ι] in
/-- Minors satisfy the relations. -/
theorem pluckerRelations_minors (M : Matrix (Fin d) ι k) : PluckerRelations (minors M) := by
  refine ⟨fun J a b hab => ?_, fun J J' => ?_⟩
  · refine Matrix.det_zero_of_column_eq hab fun c => ?_
    simp [Ne.symm hab]
  · have h : (Matrix.of fun a b => minors M (Function.update J a (J' b)) :
        Matrix (Fin d) (Fin d) k) = (M.submatrix id J).adjugate * M.submatrix id J' := by
      ext a b
      rw [Matrix.of_apply, minors_update, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
      rfl
    rw [h, Matrix.det_mul, Matrix.det_adjugate, Fintype.card_fin]
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; simp [minors]
    · change (M.submatrix id J).det ^ d * (M.submatrix id J').det = _
      rw [show (M.submatrix id J).det ^ d =
        (M.submatrix id J).det * (M.submatrix id J).det ^ (d - 1) by
          rw [← pow_succ', Nat.sub_add_cancel hd], mul_assoc]
      rfl

omit [Nonempty (Fin d → ι)] [DecidableEq ι] in
/-- A vector satisfying the relations is the minors of its coordinate matrix, up to a factor. -/
theorem PluckerRelations.presents {p : (Fin d → ι) → k} (h : PluckerRelations p) {J : Fin d → ι}
    (hJ : p J ≠ 0) :
    Presents (coordinateMatrix p J) (LinearMap.ker (coordinateMatrix p J).mulVecLin) ∧
      p = p J • minors (coordinateMatrix p J) := by
  have hmin : ∀ J', p J' = p J * minors (coordinateMatrix p J) J' := by
    intro J'
    have h2 := h.2 J J'
    have hM : (coordinateMatrix p J).submatrix id J' = (p J)⁻¹ •
        (Matrix.of fun a b => p (Function.update J a (J' b)) : Matrix (Fin d) (Fin d) k) := by
      ext a b; simp [coordinateMatrix]
    rw [minors, hM, Matrix.det_smul, Fintype.card_fin]
    refine mul_left_cancel₀ (pow_ne_zero d hJ) ?_
    rw [h2, show ∀ x : k, p J ^ d * (p J * ((p J)⁻¹ ^ d * x)) =
      p J * ((p J * (p J)⁻¹) ^ d * x) from fun x => by rw [mul_pow]; ring, mul_inv_cancel₀ hJ,
      one_pow, one_mul]
  refine ⟨⟨⟨J, isUnit_iff_ne_zero.2 fun h0 => hJ ?_⟩, rfl⟩, funext fun J' => hmin J'⟩
  rw [hmin J, minors, h0, mul_zero]

omit [Nonempty (Fin d → ι)] [Fintype ι] in
/-- The vector with one free coordinate `i` outside the chosen columns `J`, from coordinates. -/
def spanVector (p : (Fin d → ι) → k) (J : Fin d → ι) (i : ι) : ι → k :=
  p J • Pi.single i 1 - ∑ b, p (Function.update J b i) • Pi.single (J b) 1

omit [Nonempty (Fin d → ι)] in
/-- The vectors with one free coordinate lie in the subspace. -/
theorem spanVector_mem {M : Matrix (Fin d) ι k} {W : Submodule k (ι → k)} (h : Presents M W)
    (J : Fin d → ι) (i : ι) : spanVector (minors M) J i ∈ W := by
  rw [h.eq_ker, LinearMap.mem_ker]
  simp only [spanVector, map_sub, map_sum, map_smul, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one]
  rw [sub_eq_zero]
  have h2 := Matrix.mulVec_cramer (M.submatrix id J) (fun c => M c i)
  funext c
  have h3 := congr_fun h2 c
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Pi.smul_apply,
    Matrix.cramer_apply] at h3
  simp only [Pi.smul_apply, Finset.sum_apply, Matrix.col_apply, smul_eq_mul]
  refine h3.symm.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [minors_update, mul_comm]

omit [Nonempty (Fin d → ι)] in
/-- These vectors span the subspace when the chosen minor does not vanish. -/
theorem minors_smul_eq_sum {M : Matrix (Fin d) ι k} {W : Submodule k (ι → k)} (h : Presents M W)
    (J : Fin d → ι) {w : ι → k} (hw : w ∈ W) :
    minors M J • w = ∑ i, w i • spanVector (minors M) J i := by
  have hcr : ∀ b, ∑ i, w i * minors M (Function.update J b i) = 0 := fun b =>
    (mem_iff_of_presents h w).1 hw J b
  funext c
  simp only [spanVector, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun i b => w i * (minors M (Function.update J b i) *
    (Pi.single (J b) (1 : k) : ι → k) c))]
  rw [Finset.sum_eq_zero (f := fun b => ∑ i, w i * (minors M (Function.update J b i) *
    (Pi.single (J b) (1 : k) : ι → k) c)) fun b _ => by
      simp only [← mul_assoc, ← Finset.sum_mul, hcr b, zero_mul], sub_zero]
  simp [Pi.single_apply, mul_comm]

omit [Nonempty (Fin d → ι)] in
/-- The stability forms vanish exactly when the kernel is stable. -/
theorem forall_stableForm_iff {M : Matrix (Fin d) ι k} {W : Submodule k (ι → k)}
    (h : Presents M W) (T : (ι → k) →ₗ[k] (ι → k)) :
    (∀ J i J' a, eval (minors M) (stableForm T J i J' a) = 0) ↔ W ≤ W.comap T := by
  have heval : ∀ J i J' a, eval (minors M) (stableForm T J i J' a) =
      ∑ l, T (spanVector (minors M) J i) l * minors M (Function.update J' a l) := by
    intro J i J' a
    simp only [stableForm, spanVector, map_sub, map_mul, map_sum, eval_X, eval_C, map_smul,
      Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
      Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
  simp only [heval]
  refine ⟨fun hall w hw => ?_, fun hle J i J' a => ?_⟩
  · obtain ⟨J, hJ⟩ := h.exists_isUnit_minor
    have hTv : ∀ i, T (spanVector (minors M) J i) ∈ W := fun i =>
      (mem_iff_of_presents h _).2 fun J' a => hall J i J' a
    have : minors M J • T w ∈ W := by
      rw [← map_smul, minors_smul_eq_sum h J hw, map_sum]
      exact Submodule.sum_mem _ fun i _ => by rw [map_smul]; exact W.smul_mem _ (hTv i)
    exact (W.smul_mem_iff hJ.ne_zero).1 this
  · exact (mem_iff_of_presents h _).1 (hle (spanVector_mem h J i)) J' a

/-- The Plücker points of stable subspaces form a closed set. -/
theorem isClosed_pluckerImage (T : (ι → k) →ₗ[k] (ι → k)) : IsClosed (pluckerImage d T) := by
  rw [AffineVariety.isClosed_iff_coneOver]
  have hset : AffineVariety.coneOver (pluckerImage d T) = {p | PluckerRelations p ∧
      ∀ J i J' a, eval p (stableForm T J i J' a) = 0} := by
    ext p
    have hhom : ∀ (c : k) (q : (Fin d → ι) → k) J i J' a,
        eval (c • q) (stableForm T J i J' a) = c * c * eval q (stableForm T J i J' a) := by
      intro c q J i J' a
      simp only [stableForm, map_sub, map_mul, map_sum, eval_X, eval_C, Pi.smul_apply, smul_eq_mul,
        mul_sub, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun l _ => by ring
      · exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring
    have hrel : ∀ (c : k) (q : (Fin d → ι) → k), PluckerRelations q → PluckerRelations (c • q) := by
      intro c q hq
      refine ⟨fun J a b hab => by simp [hq.1 J a b hab], fun J J' => ?_⟩
      have hM : (Matrix.of fun a b => (c • q) (Function.update J a (J' b)) :
          Matrix (Fin d) (Fin d) k) = c • Matrix.of fun a b => q (Function.update J a (J' b)) := by
        ext; simp
      rw [hM, Matrix.det_smul, Fintype.card_fin, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        smul_eq_mul, mul_pow]
      linear_combination (c ^ d * c) * hq.2 J J'
    rcases eq_or_ne p 0 with rfl | hp
    · refine iff_of_true (AffineVariety.zero_mem_coneOver _) ⟨⟨fun _ _ _ _ => rfl, fun J J' => ?_⟩,
        fun J i J' a => ?_⟩
      · simp
      · simpa using hhom 0 0 J i J' a
    rw [AffineVariety.mem_coneOver_iff hp]
    constructor
    · rintro ⟨W, ⟨hW, hst⟩, hWp⟩
      obtain ⟨M, hM⟩ := exists_presents hW
      rw [pluckerPoint_eq hM, Projectivization.mk_eq_mk_iff'] at hWp
      obtain ⟨c, hc⟩ := hWp
      have hc0 : c ≠ 0 := fun h0 => hM.minors_ne_zero (by rw [← hc, h0, zero_smul])
      have hp' : p = c⁻¹ • minors M := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
      rw [hp']
      exact ⟨hrel _ _ (pluckerRelations_minors M), fun J i J' a => by
        rw [hhom, (forall_stableForm_iff hM T).2 hst, mul_zero]⟩
    · rintro ⟨hpr, hst⟩
      obtain ⟨J, hJ⟩ := Function.ne_iff.1 hp
      obtain ⟨hpres, heq⟩ := hpr.presents hJ
      refine ⟨_, ⟨?_, (forall_stableForm_iff hpres T).1 fun J₁ i J' a => ?_⟩, ?_⟩
      · obtain ⟨S, hS⟩ := exists_rightInverse hpres.exists_isUnit_minor.choose_spec
        rw [(LinearMap.quotKerEquivOfSurjective _ fun v =>
          ⟨S *ᵥ v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]⟩
            ).finrank_eq, Module.finrank_pi, Fintype.card_fin]
      · have h1 := hst J₁ i J' a
        rw [heq, hhom] at h1
        exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hJ hJ)
      · rw [pluckerPoint_eq hpres, Projectivization.mk_eq_mk_iff']
        refine ⟨(p J)⁻¹, ?_⟩
        calc (p J)⁻¹ • p = (p J)⁻¹ • (p J • minors (coordinateMatrix p J)) :=
              congrArg ((p J)⁻¹ • ·) heq
          _ = _ := by rw [smul_smul, inv_mul_cancel₀ hJ, one_smul]
  rw [hset, AffineVariety.isClosed_iff_isAlgebraicSet]
  refine ⟨(Set.range fun x : (Fin d → ι) × Fin d × Fin d =>
      if x.2.1 = x.2.2 then (0 : MvPolynomial (Fin d → ι) k)
      else X (Function.update x.1 x.2.1 (x.1 x.2.2))) ∪
    (Set.range fun x : (Fin d → ι) × (Fin d → ι) => X x.1 ^ d * X x.2 -
      X x.1 * (Matrix.of fun a b => X (Function.update x.1 a (x.2 b)) :
        Matrix (Fin d) (Fin d) (MvPolynomial (Fin d → ι) k)).det) ∪
    Set.range fun x : (Fin d → ι) × ι × (Fin d → ι) × Fin d =>
      stableForm T x.1 x.2.1 x.2.2.1 x.2.2.2, ?_⟩
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range, Prod.exists, or_imp, forall_and,
    forall_exists_index, PluckerRelations]
  have hdet : ∀ (J J' : Fin d → ι), eval p (Matrix.of fun a b => X (Function.update J a (J' b)) :
      Matrix (Fin d) (Fin d) (MvPolynomial (Fin d → ι) k)).det =
        (Matrix.of fun a b => p (Function.update J a (J' b)) : Matrix (Fin d) (Fin d) k).det := by
    intro J J'
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp
  refine and_congr (and_congr ⟨fun h q J a b hq => ?_, fun h J a b hab => ?_⟩
    ⟨fun h q J J' hq => ?_, fun h J J' => ?_⟩) ⟨fun h q J i J' a hq => ?_, fun h J i J' a => ?_⟩
  · subst hq
    split_ifs with hab
    · exact map_zero _
    · rw [eval_X]; exact h J a b hab
  · simpa [hab] using h _ J a b rfl
  · subst hq
    simp [hdet, h J J']
  · simpa [hdet, sub_eq_zero] using h _ J J' rfl
  · subst hq; exact h J i J' a
  · exact h _ J i J' a rfl

/-- The stable subspaces between two fixed ones, the larger cut out by a linear map, form a
closed set of Plücker points. -/
theorem isClosed_pluckerImage_between {P : Type*} [AddCommGroup P] [Module k P]
    (T : (ι → k) →ₗ[k] (ι → k)) (S : Submodule k (ι → k)) (φ : (ι → k) →ₗ[k] P) :
    IsClosed (pluckerPoint d '' {W : Submodule k (ι → k) |
      Module.finrank k ((ι → k) ⧸ W) = d ∧ W ≤ W.comap T ∧ S ≤ W ∧ W ≤ LinearMap.ker φ}) := by
  let C : Set ((Fin d → ι) → k) := {p | (∀ v ∈ S, ∀ J a,
    ∑ i, v i * p (Function.update J a i) = 0) ∧ ∀ J i, φ (spanVector p J i) = 0}
  have hC : AffineVariety.IsCone C := fun c p hp => ⟨fun v hv J a => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, hp.1 v hv J a,
        mul_zero],
    fun J i => by
      rw [show spanVector (c • p) J i = c • spanVector p J i by
        simp [spanVector, smul_sub, Finset.smul_sum, smul_smul], map_smul, hp.2, smul_zero]⟩
  have hcl : IsClosed C := by
    refine (AffineVariety.isClosed_iff_isAlgebraicSet _).2
      ⟨(⋃ v ∈ S, ⋃ J : Fin d → ι, ⋃ a, {∑ i, MvPolynomial.C (v i) *
          MvPolynomial.X (Function.update J a i)}) ∪
        ⋃ J : Fin d → ι, ⋃ i, ⋃ f : Module.Dual k P, {MvPolynomial.C (f (φ (Pi.single i 1))) *
          MvPolynomial.X J - ∑ b, MvPolynomial.C (f (φ (Pi.single (J b) 1))) *
            MvPolynomial.X (Function.update J b i)}, ?_⟩
    ext p
    have hφ : ∀ (f : Module.Dual k P) J i, f (φ (spanVector p J i)) =
        f (φ (Pi.single i 1)) * p J -
          ∑ b, f (φ (Pi.single (J b) 1)) * p (Function.update J b i) := fun f J i => by
      simp [spanVector, mul_comm]
    simp only [C, Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_singleton_iff, or_imp,
      forall_and, forall_exists_index]
    refine and_congr ⟨fun h p v hv J a hp => hp ▸ by simpa using h v hv J a,
      fun h v hv J a => by simpa using h _ v hv J a rfl⟩
      ⟨fun h p J i f hp => hp ▸ by simpa [hφ f J i] using congrArg f (h J i),
      fun h J i => (Module.forall_dual_apply_eq_zero_iff k _).1 fun f => by
        simpa [hφ f J i] using h _ J i f rfl⟩
  convert (isClosed_pluckerImage T).inter (AffineVariety.isClosed_pointsOf hcl hC) using 1
  ext p
  constructor
  · rintro ⟨W, ⟨hW, hT, hS, hφ⟩, rfl⟩
    refine ⟨⟨W, ⟨hW, hT⟩, rfl⟩, ?_⟩
    obtain ⟨M, hM⟩ := exists_presents hW
    obtain ⟨a, ha⟩ := exists_rep_pluckerPoint hM
    refine (show (pluckerPoint d W).rep ∈ C from ha ▸ hC (a : k) (minors M) ⟨fun v hv J b => ?_,
      fun J i => hφ (spanVector_mem hM J i)⟩)
    exact (mem_iff_of_presents hM v).1 (hS hv) J b
  · rintro ⟨⟨W, ⟨hW, hT⟩, rfl⟩, hp⟩
    obtain ⟨M, hM⟩ := exists_presents hW
    obtain ⟨a, ha⟩ := exists_rep_pluckerPoint hM
    have hp' : minors M ∈ C := by
      have h1 := hC ((a⁻¹ : kˣ) : k) _ (show (pluckerPoint d W).rep ∈ C from hp)
      rwa [ha, Units.smul_def, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        one_smul] at h1
    refine ⟨W, ⟨hW, hT, fun v hv => (mem_iff_of_presents hM v).2 (hp'.1 v hv), fun w hw => ?_⟩,
      rfl⟩
    obtain ⟨J, hJ⟩ := hM.exists_isUnit_minor
    have h1 : φ (minors M J • w) = 0 := by
      rw [minors_smul_eq_sum hM J hw, map_sum]
      exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hp'.2, smul_zero]
    rw [map_smul] at h1
    exact LinearMap.mem_ker.2 ((smul_eq_zero.1 h1).resolve_left hJ.ne_zero)

end Closed

end Grassmannian
