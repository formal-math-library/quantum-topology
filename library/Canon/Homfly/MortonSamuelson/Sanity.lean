/-
Tests for the renormalised generators and the gradings of Morton and Samuelson.
-/
import Canon.EllipticHall.Basic.Sanity
import Canon.Homfly.MortonSamuelson
import Canon.Homfly.MortonSamuelson.Witnesses.Centre
import Canon.Homfly.TorusSkein.Sanity
import Canon.Lemmas.FurtherTheory.MortonSamuelson.Existence
import Canon.Lemmas.Homfly.FramedSkein.Cables.Meridian
import Canon.Lemmas.StatementNotions.TorusGrading
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.GradedAlgebra.Basic

/-!
# Tests for `EllipticHall.DiagonalAlgebra.w` and the two `gradedPiece`

* In the quantum torus `w_x` is the shift by `x`, so no `w_x` vanishes, two of them are different,
  and `[w_x, w_y] = (s^D - s^(-D)) w_(x+y)` there; in the algebra itself
  `[w_(1,0), w_(0,1)] = (s - s⁻¹) w_(1,1)` and `[w_(1,2), w_(1,0)] = (s⁻² - s²) w_(2,2)`.
* `SL₂(ℤ)` permutes the `w_x`.
* The elliptic Hall algebra is the direct sum of its graded pieces.  For `s` of infinite order `u_x`
  has degree `x` and no other, and the centre is the field of scalars, a proper part of degree zero.
* The skein algebra is the direct sum of its graded pieces, whose classes add under stacking and
  which the matrices permute.  `P_x` has class `x`; where `s² ≠ 1` and `v² ≠ 1` an embedded curve has
  its homology class and no other, and so has every `P_x` over `ℚ(s, v)`.
-/

noncomputable section

open Matrix
open scoped DirectSum

namespace EllipticHall.DiagonalAlgebra

open EllipticHall.Tests

variable {K : Type*} [Field K]

/-- In the quantum torus `w_x` is the shift by `x`, and the shifts satisfy the commutator law of
the skein algebra. -/
theorem exists_representation_w (s : Kˣ) (hs : ∀ n : ℕ, 0 < n → qDiff s n ≠ 0) :
    ∃ φ : DiagonalAlgebra s →ₐ[K] Module.End K (ℤ × ℤ → K),
      (∀ x : Index, φ (w s x) = torusShift s x) ∧
      ∀ x y : ℤ × ℤ, torusShift s x * torusShift s y - torusShift s y * torusShift s x =
        qDiff s (det x y) • torusShift s (x + y) := by
  obtain ⟨φ, hφ, hc⟩ := diagonal_normalised s hs
  refine ⟨φ, fun x => ?_, hc⟩
  rw [← hφ x, w]
  congr 2
  simp [deg, inv_pow]

/-- `[w_(1,0), w_(0,1)] = (s - s⁻¹) w_(1,1)`, as for the curves on the torus. -/
theorem w_commutator_basic (s : Kˣ) :
    w s ⟨(1, 0), by decide⟩ * w s ⟨(0, 1), by decide⟩ - w s ⟨(0, 1), by decide⟩ * w s ⟨(1, 0), by decide⟩ =
      ((s : K) - (s : K)⁻¹) • w s ⟨(1, 1), by decide⟩ := by
  have h := diagonal_commutator_basic s
  simp only [w, smul_mul_smul_comm, ← h, smul_smul]
  norm_num
  rw [smul_sub]
  rw [show ((s : K) - (s : K)⁻¹) * ((s : K)⁻¹ - (s : K)) =
    -(((s : K)⁻¹ - (s : K)) * ((s : K)⁻¹ - (s : K))) by ring]
  simp only [neg_smul, sub_neg_eq_add]
  abel

/-- `[w_(1,2), w_(1,0)] = (s⁻² - s²) w_(2,2)`: the scalar of `w_(2,2)` has degree two. -/
theorem w_commutator_two (s : Kˣ) :
    w s ⟨(1, 2), by decide⟩ * w s ⟨(1, 0), by decide⟩ - w s ⟨(1, 0), by decide⟩ * w s ⟨(1, 2), by decide⟩ =
      ((s : K)⁻¹ ^ 2 - (s : K) ^ 2) • w s ⟨(2, 2), by decide⟩ := by
  have h := diagonal_commutator_two s
  simp only [w, smul_mul_smul_comm, smul_smul]
  norm_num [Int.gcd]
  rw [← smul_sub, h, smul_smul, Units.val_inv_eq_inv_val]
  congr 1
  field_simp
  ring

/-- A matrix sends `w_x` to `w_(γ x)`. -/
theorem slAction_w (s : Kˣ) (γ : SpecialLinearGroup (Fin 2) ℤ) (x : Index) :
    slAction s γ (w s x) = w s (moveIndex γ x) := by
  rw [w, w, map_smul, diagonal_slAction_u]
  have h : Int.gcd (moveVec γ x).1 (moveVec γ x).2 = Int.gcd (x : ℤ × ℤ).1 (x : ℤ × ℤ).2 :=
    deg_moveVec γ x
  exact congrArg (fun d : ℕ => ((s : K)⁻¹ ^ d - (s : K) ^ d) • u s (moveIndex γ x)) h.symm

/-- The unit has degree zero. -/
theorem one_mem_gradedPiece (s : Kˣ) : (1 : DiagonalAlgebra s) ∈ gradedPiece s 0 :=
  Submodule.subset_span ⟨[], by simp, by simp⟩

/-- Degrees add under multiplication. -/
theorem gradedMonoid_gradedPiece (s : Kˣ) : SetLike.GradedMonoid (gradedPiece s) where
  one_mem := one_mem_gradedPiece s
  mul_mem m n a b ha hb := by
    have h : a * b ∈ gradedPiece s m * gradedPiece s n := Submodule.mul_mem_mul ha hb
    rw [gradedPiece, gradedPiece, Submodule.span_mul_span] at h
    refine Submodule.span_le.2 ?_ h
    rintro _ ⟨_, ⟨l, rfl, rfl⟩, _, ⟨l', rfl, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨l ++ l', by simp, by simp⟩

/-- The elliptic Hall algebra is the direct sum of its graded pieces. -/
theorem isInternal_gradedPiece (s : Kˣ) : DirectSum.IsInternal (gradedPiece s) := by
  have := gradedMonoid_gradedPiece s
  let g (x : Index) : AddMonoidAlgebra (DiagonalAlgebra s) (ℤ × ℤ) :=
    AddMonoidAlgebra.single (x : ℤ × ℤ) (u s x)
  have hg : ∀ ⦃a b⦄, IsHallRelation (diagonalTerm s) a b →
      FreeAlgebra.lift K g a = FreeAlgebra.lift K g b := by
    intro a b h
    have hr := RingQuot.mkAlgHom_rel K h
    induction h using IsHallRelation.elim with
    | collinear x y h =>
      simp only [map_mul, gen, FreeAlgebra.lift_ι_apply, g, AddMonoidAlgebra.single_mul_single] at hr ⊢
      rw [add_comm (y : ℤ × ℤ)]
      exact congrArg _ hr
    | triangle x y z hx h hz =>
      simp only [map_mul, map_sub, map_smul, gen, FreeAlgebra.lift_ι_apply, g, diagonalTerm,
        AddMonoidAlgebra.single_mul_single] at hr ⊢
      rw [add_comm (y : ℤ × ℤ), ← hz, ← AddMonoidAlgebra.single_sub, AddMonoidAlgebra.smul_single, AddMonoidAlgebra.smul_single]
      exact congrArg _ hr
  let f : DiagonalAlgebra s →ₐ[K] AddMonoidAlgebra (DiagonalAlgebra s) (ℤ × ℤ) :=
    RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K g, hg⟩
  have hf : ∀ x, f (u s x) = g x := fun x =>
    (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  have hfn : ∀ n, ∀ e ∈ gradedPiece s n, f e = AddMonoidAlgebra.single n e := by
    intro n e he
    refine Submodule.span_induction (fun e he => ?_) (by simp) (fun a b _ _ ha hb => ?_)
      (fun c a _ ha => ?_) he
    · obtain ⟨l, rfl, rfl⟩ := he
      clear * - hf
      induction l with
      | nil => simp [AddMonoidAlgebra.one_def]
      | cons x l ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, hf, g] at ih ⊢
        rw [ih, AddMonoidAlgebra.single_mul_single]
    · rw [map_add, ha, hb, AddMonoidAlgebra.single_add]
    · rw [map_smul, ha, AddMonoidAlgebra.smul_single]
  have hcoe : ∀ (x : ⨁ n, gradedPiece s n) (n : ℤ × ℤ),
      (f (DirectSum.coeAddMonoidHom (gradedPiece s) x)).coeff n = x n := by
    intro x n
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i e => 
      rw [DirectSum.coeAddMonoidHom_of, hfn i e e.2, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases h : i = n
      · subst h; simp
      · rw [if_neg h, DirectSum.of_eq_of_ne _ _ _ (Ne.symm h)]; rfl
    | add x y hx hy => simp [hx, hy]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => DFinsupp.ext fun n => Subtype.ext ?_,
    fun e => ?_⟩
  · rw [← hcoe x n, hx, map_zero]; rfl
  · change e ∈ (DirectSum.coeAlgHom (gradedPiece s)).range
    obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective K (IsHallRelation (diagonalTerm s)) e
    induction a using FreeAlgebra.induction with
    | grade0 c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
    | grade1 x => exact ⟨DirectSum.of (fun n => gradedPiece s n) x ⟨u s x, Submodule.subset_span ⟨[x], by simp, by simp⟩⟩, DirectSum.coeAlgHom_of _ _ _⟩
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
    | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- An element that is not zero has at most one degree. -/
theorem eq_of_mem_gradedPiece {s : Kˣ} {e : DiagonalAlgebra s} (he : e ≠ 0) {m n : ℤ × ℤ}
    (hm : e ∈ gradedPiece s m) (hn : e ∈ gradedPiece s n) : m = n :=
  by_contra fun h => he (Submodule.disjoint_def.1
    ((isInternal_gradedPiece s).submodule_iSupIndep.pairwiseDisjoint h) e hm hn)

/-- For `s` of infinite order the generator `u_x` has degree `x` and no other, and a product of two
generators has the sum of their degrees and no other. -/
theorem u_mem_gradedPiece_iff (s : Kˣ) (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (x y : Index)
    (n : ℤ × ℤ) :
    (u s x ∈ gradedPiece s n ↔ n = x) ∧
      (u s x * u s y ∈ gradedPiece s n ↔ n = (x : ℤ × ℤ) + y) := by
  obtain ⟨φ, hφ⟩ := exists_torusRepresentation s fun n hn => qDiff_ne_zero s hs (by omega)
  have hc : ∀ x : Index, torusScalar s (x : ℤ × ℤ) ≠ 0 := fun x =>
    inv_ne_zero (qDiff_ne_zero s hs (by have := deg_pos x.2; omega))
  have hx : u s x ∈ gradedPiece s x := Submodule.subset_span ⟨[x], by simp, by simp⟩
  have hxy : u s x * u s y ∈ gradedPiece s ((x : ℤ × ℤ) + y) :=
    Submodule.subset_span ⟨[x, y], by simp, by simp⟩
  refine ⟨⟨fun h => eq_of_mem_gradedPiece (fun h0 => ?_) h hx, fun h => h ▸ hx⟩,
    ⟨fun h => eq_of_mem_gradedPiece (fun h0 => ?_) h hxy, fun h => h ▸ hxy⟩⟩
  · have h1 := congrArg φ h0
    rw [hφ, map_zero] at h1
    exact torusShift_ne_zero s x ((smul_eq_zero.1 h1).resolve_left (hc x))
  · have h1 := congrArg φ h0
    rw [map_mul, hφ, hφ, smul_mul_smul_comm, torusShift_mul, smul_smul, map_zero] at h1
    exact torusShift_ne_zero s _ ((smul_eq_zero.1 h1).resolve_left
      (mul_ne_zero (mul_ne_zero (hc x) (hc y)) (Units.ne_zero _)))

/-- **The centre is the field of scalars**, in characteristic zero and for `s` of infinite order.
It has degree zero, but `u_(1,0) u_(-1,0)` has degree zero too and is not central. -/
theorem center_eq_bot [CharZero K] (s : Kˣ) (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) :
    Subalgebra.center K (DiagonalAlgebra s) = ⊥ ∧
      (∀ e ∈ Subalgebra.center K (DiagonalAlgebra s), e ∈ gradedPiece s 0) ∧
      u s ⟨(1, 0), by decide⟩ * u s ⟨(-1, 0), by decide⟩ ∈ gradedPiece s 0 ∧
      u s ⟨(1, 0), by decide⟩ * u s ⟨(-1, 0), by decide⟩ ∉
        Subalgebra.center K (DiagonalAlgebra s) := by
  have hbot := FurtherNotions.HallCentre.center_eq_bot hs
  refine ⟨hbot, fun e he => ?_, (u_mem_gradedPiece_iff s hs _ _ _).2.2 rfl, fun h => ?_⟩
  · obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 (hbot ▸ he)
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (one_mem_gradedPiece s)
  · obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hbot ▸ h)
    obtain ⟨ε, hε⟩ := FurtherNotions.HallCentre.exists_algHom_of_bracket s hs (fun _ => (0 : K)) (by simp)
    have hu : ε (u s ⟨(1, 0), by decide⟩) = 0 := by
      have h1 := hε ⟨(1, 0), by decide⟩
      rw [wVec, dif_neg (by decide), map_smul] at h1
      exact (smul_eq_zero.1 h1).resolve_left (qDiff_ne_zero s hs (by decide))
    have h0 := congrArg ε hc
    rw [AlgHom.commutes, map_mul, hu, zero_mul, Algebra.algebraMap_self, RingHom.id_apply] at h0
    rw [h0, map_zero] at hc
    simpa using (u_mem_gradedPiece_iff s hs ⟨(1, 0), by decide⟩ ⟨(-1, 0), by decide⟩ (1, 0)).2.1
      (hc ▸ zero_mem _)

/-- Where no `s^n - s^(-n)` vanishes no `w_x` is zero and different vectors have different `w_x`. -/
theorem w_injective_of_ne_zero (s : Kˣ) (hs : ∀ n : ℕ, 0 < n → qDiff s n ≠ 0) :
    Function.Injective (w s) ∧ ∀ x, w s x ≠ 0 := by
  obtain ⟨φ, hφ, -⟩ := exists_representation_w s hs
  refine ⟨fun x y h => Subtype.ext ?_, fun x h => ?_⟩
  · have h1 := congrArg φ h
    rw [hφ, hφ] at h1
    by_contra hne
    have h2 := congrFun (LinearMap.congr_fun h1 (Pi.single 0 1)) (x : ℤ × ℤ)
    have h3 : (x : ℤ × ℤ) - y ≠ 0 := sub_ne_zero.2 hne
    have h4 : det (x : ℤ × ℤ) x = 0 := by simp only [det]; ring
    simp [torusShift, h3, h4] at h2
  · exact torusShift_ne_zero s x (by rw [← hφ x, h, map_zero])

/-- Over `ℚ(X)` no `w_x` is zero and different vectors have different `w_x`. -/
theorem w_injective :
    Function.Injective (w indeterminate) ∧ ∀ x, w indeterminate x ≠ 0 :=
  w_injective_of_ne_zero indeterminate qDiff_indeterminate

end EllipticHall.DiagonalAlgebra

namespace Homfly.TorusAlgebra

open scoped Manifold ContDiff

open EllipticHall

variable {K : Type*} [Field K] {v s : Kˣ}

/-- Homology classes add under stacking, and the pieces span the skein algebra of the torus. -/
theorem gradedMonoid_gradedPiece :
    SetLike.GradedMonoid (gradedPiece v s) ∧ ⨆ n, gradedPiece v s n = ⊤ := by
  refine ⟨{ one_mem := one_mem_gradedPiece, mul_mem := fun _ _ _ _ => mul_mem_gradedPiece }, ?_⟩
  rw [← Submodule.ker_mkQ (⨆ n, gradedPiece v s n), LinearMap.ker_eq_top]
  refine FramedSkein.hom_ext fun m b hb => ?_
  choose d hd using fun i => exists_hasDegree_band (p := fun x => x.1.1)
    (continuous_fst.comp continuous_fst) hb i
  choose d' hd' using fun i => exists_hasDegree_band (p := fun x => x.1.2)
    (continuous_snd.comp continuous_fst) hb i
  refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_iSup_of_mem (∑ i, (d i, d' i)) ?_)
  exact Submodule.subset_span ⟨m, b, hb, fun i => (d i, d' i), fun i => ⟨hd i, hd' i⟩, rfl, rfl⟩

/-- **The skein algebra of the torus is the direct sum of its graded pieces**, at any parameters. -/
theorem isInternal_gradedPiece : DirectSum.IsInternal (gradedPiece v s) := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨iSupIndep_def.2 fun n => Submodule.disjoint_def.2 fun P hP hP' => ?_,
      gradedMonoid_gradedPiece.2⟩
  obtain ⟨π, hπ⟩ := StatementNotions.TorusGrading.exists_projection (v := v) (s := s) n
  have hker : ⨆ (m) (_ : m ≠ n), gradedPiece v s m ≤ LinearMap.ker π :=
    iSup₂_le fun m hm Q hQ => by rw [LinearMap.mem_ker, hπ m Q hQ, if_neg hm]
  simpa [hπ n P hP] using hker hP'

/-- An element that is not zero has at most one class. -/
theorem eq_of_mem_gradedPiece {P : TorusAlgebra v s} (h0 : P ≠ 0) {m n : ℤ × ℤ}
    (hm : P ∈ gradedPiece v s m) (hn : P ∈ gradedPiece v s n) : m = n :=
  by_contra fun h => h0 (Submodule.disjoint_def.1
    (isInternal_gradedPiece.submodule_iSupIndep.pairwiseDisjoint h) P hm hn)

/-- Where `s² ≠ 1` and `v² ≠ 1` an embedded curve on the torus is not zero. -/
theorem decorate_core_ne_zero (hs : (s : K) ^ 2 ≠ 1) (hv : (v : K) ^ 2 ≠ 1)
    (γ : SpecialLinearGroup (Fin 2) ℤ) :
    (decorate _ _ _ γ (FramedAnnulus.closure _ _ _ ([] : List (Fin (1 - 1) × Bool))) :
      TorusAlgebra v s) ≠ 0 := by
  have hδ : ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹) ≠ 0 := by
    refine div_ne_zero (sub_ne_zero.2 fun h => hv ?_) (sub_ne_zero.2 fun h => hs ?_) <;> rw [sq]
    · nth_rw 1 [← h]; exact v.inv_mul
    · nth_rw 1 [h]; exact s.inv_mul
  intro h
  have h1 := mappingClassMap_decorate (a := (↑v⁻¹ : K)) (z := (s : K) - ↑s⁻¹)
    (δ := ((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) (Cables.meridianMatrix * γ⁻¹) γ
    (FramedAnnulus.closure _ _ _ ([] : List (Fin (1 - 1) × Bool)))
  have h2 := Cables.shellMap_decorate_meridian v⁻¹ ((s : K) - ↑s⁻¹)
    (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
  rw [inv_mul_cancel_right] at h1
  rw [← h1] at h2
  erw [h, map_zero] at h2
  exact FramedAnnulus.one_ne_zero_of_sq_ne_one v s hs ((smul_eq_zero.1 h2.symm).resolve_left hδ)

/-- Where `s² ≠ 1` and `v² ≠ 1` the embedded curve with the first column of `γ` as homology class
has this class and no other. -/
theorem decorate_core_mem_gradedPiece_iff (hs : (s : K) ^ 2 ≠ 1) (hv : (v : K) ^ 2 ≠ 1)
    (γ : SpecialLinearGroup (Fin 2) ℤ) (n : ℤ × ℤ) :
    (decorate _ _ _ γ (FramedAnnulus.closure _ _ _ ([] : List (Fin (1 - 1) × Bool))) :
      TorusAlgebra v s) ∈ gradedPiece v s n ↔ n = (γ 0 0, γ 1 0) := by
  have h := decorate_closure_mem_gradedPiece (v := v) (s := s) γ ([] : List (Fin (1 - 1) × Bool))
  rw [Nat.cast_one, one_mul, one_mul] at h
  exact ⟨fun h' => eq_of_mem_gradedPiece (decorate_core_ne_zero hs hv γ) h' h, fun h' => h' ▸ h⟩

/-- The element `P_x` has homology class `x`. -/
theorem slopePowerSum_mem_gradedPiece {x : ℤ × ℤ} {P : TorusAlgebra v s}
    (hP : IsSlopePowerSum v s x P) : P ∈ gradedPiece v s x :=
  hP.mem_gradedPiece

/-- Over `ℚ(s, v)` the element `P_x` has no other class. -/
theorem slopePowerSum_mem_gradedPiece_iff {K : Type} [Field K]
    [Algebra (MvPolynomial (Fin 2) ℚ) K] [IsFractionRing (MvPolynomial (Fin 2) ℚ) K]
    (s v : Kˣ) (hs : (s : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 0))
    (hv : (v : K) = algebraMap (MvPolynomial (Fin 2) ℚ) K (MvPolynomial.X 1)) {x n : ℤ × ℤ}
    {P : TorusAlgebra v s} (hP : IsSlopePowerSum v s x P) : P ∈ gradedPiece v s n ↔ n = x := by
  refine ⟨fun h => eq_of_mem_gradedPiece (fun h0 => ?_) h hP.mem_gradedPiece,
    fun h => h ▸ hP.mem_gradedPiece⟩
  have hs' : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1 := fun n hn => SkeinStructure.zpow_parameter_ne_one hs hn
  obtain ⟨Φ, ⟨hΦ, -⟩, -⟩ := FurtherTheory.existsUnique_algEquiv_w s v hs hv
  have hx := ne_zero_of_isSlopePowerSum hP
  refine (DiagonalAlgebra.w_injective_of_ne_zero s fun n hn => qDiff_ne_zero s hs' (by omega)).2
    ⟨x, hx⟩ ?_
  rw [← (hΦ x hx).2 P hP, h0, map_zero]

/-- A matrix `γ` carries the combinations of links of class `n` to those of class `γ n`. -/
theorem mappingClassMap_mem_gradedPiece (γ : SpecialLinearGroup (Fin 2) ℤ) {n : ℤ × ℤ}
    {P : TorusAlgebra v s} (hP : P ∈ gradedPiece v s n) :
    mappingClassMap _ _ _ γ P ∈ gradedPiece v s (moveVec γ n) := by
  induction hP using Submodule.span_induction with
  | mem P hP =>
    obtain ⟨m, b, hb, d, hd, rfl, rfl⟩ := hP
    rw [mappingClassMap_mk]
    refine Submodule.subset_span ⟨m, _, _, fun i => moveVec γ (d i), fun i => ?_, ?_, rfl⟩
    · obtain ⟨⟨L, hL, hLb, hLd⟩, M, hM, hMb, hMd⟩ := hd i
      refine ⟨⟨fun t => (γ 0 0 : ℝ) * L t + (γ 0 1 : ℝ) * M t, by fun_prop, fun t => ?_,
        fun t => ?_⟩, fun t => (γ 1 0 : ℝ) * L t + (γ 1 1 : ℝ) * M t, by fun_prop, fun t => ?_,
        fun t => ?_⟩
      · simp [Circle.exp_add, Circle.exp_intCast_mul, hLb, hMb]
      · simp only [hLd, hMd, moveVec]; push_cast; ring
      · simp [Circle.exp_add, Circle.exp_intCast_mul, hLb, hMb]
      · simp only [hLd, hMd, moveVec]; push_cast; ring
    · simp [moveVec, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Finset.sum_add_distrib,
        Finset.mul_sum]
  | zero => rw [map_zero]; exact zero_mem _
  | add P Q _ _ hP hQ => rw [map_add]; exact add_mem hP hQ
  | smul c P _ hP => rw [map_smul]; exact Submodule.smul_mem _ c hP

end Homfly.TorusAlgebra

end
