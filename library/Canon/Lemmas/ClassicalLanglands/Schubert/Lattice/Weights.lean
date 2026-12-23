/-
Torus weights of the Plücker coordinates of points in semi-infinite orbits.
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.Cells

/-!
# Weights of Plücker coordinates

The lattice of `u t^y`, `u` in `N(k((t)))`, is presented by the rows of the matrix of `u⁻¹` at
the positions outside the monomial lattice of `t^y`.  Its non-zero Plücker coordinates have
weights below that of these positions, and the coordinate at these positions is `1`.

## Main definitions

* `HopfAlgebra.WeightRep.presentation`: the presenting matrix.
* `HopfAlgebra.WeightRep.coordWeight`: the weight of a coordinate.
* `HopfAlgebra.WeightRep.traceForm`: the form of the representation on coweights.

## Main results

* `HopfAlgebra.WeightRep.presents_lattice`: the presentation.
* `HopfAlgebra.WeightRep.coordWeight_sub_of_forall`: the bound on the weights.
* `HopfAlgebra.WeightRep.sub_mem_corootCone_of_traceForm`: the bound on the coweights.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup ArcGroup)
open LaurentSeries Grassmannian
open scoped Matrix

universe u

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)

/-- The weight of a coordinate. -/
def coordWeight {N d : ℕ} (J : Fin d → Fin n × Fin (2 * N)) : X := ∑ a, V.χ (J a).1

/-- The form of the representation: `y ↦ ∑ ⟨χ, y⟩ χ` over the weights `χ`. -/
def traceForm : Y →+ X where
  toFun y := ∑ l, V.exps y l • V.χ l
  map_zero' := by simp [exps]
  map_add' y z := by simp only [exps_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]

/-- The positions outside the lattice of a translation, enumerated. -/
def baseCoord {N d : ℕ} {y : Y} (hd : (outside N (V.exps y)).card = d) :
    Fin d → Fin n × Fin (2 * N) :=
  fun a => ((Finset.equivFinOfCardEq hd).symm a).1

/-- The weight of the positions outside the lattice of a translation. -/
theorem coordWeight_baseCoord {N d : ℕ} {y : Y}
    (h : ∀ i, -(N : ℤ) ≤ V.exps y i ∧ V.exps y i ≤ N) (hd : (outside N (V.exps y)).card = d) :
    V.coordWeight (V.baseCoord hd) = V.traceForm y + N • ∑ l, V.χ l := by
  have h1 : V.coordWeight (V.baseCoord hd) = ∑ p ∈ outside N (V.exps y), V.χ p.1 := by
    rw [← Finset.sum_coe_sort (outside N (V.exps y)) fun p => V.χ p.1]
    exact (Finset.equivFinOfCardEq hd).symm.sum_comp fun p => V.χ p.1.1
  rw [h1, sum_outside h, traceForm, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← natCast_zsmul, Int.toNat_of_nonneg (show (0 : ℤ) ≤ V.exps y l + N by
    have := h l; omega), add_smul, natCast_zsmul]

/-- The rows of the matrix of `u⁻¹` outside the lattice of a translation. -/
def presentation (u : LoopGroup k H k) {N d : ℕ} {y : Y}
    (hd : (outside N (V.exps y)).card = d) : Matrix (Fin d) (Fin n × Fin (2 * N)) k :=
  (windowMatrix N N (V.mat u⁻¹)).submatrix (V.baseCoord hd) id

variable (b : D.P.Base) [Finite ι] [D.P.IsReduced] [NeZero (2 : k)]

variable {b} in
omit [Finite ι] [D.P.IsReduced] [NeZero (2 : k)] in
/-- An entry between two positions is `1` on the diagonal and otherwise raises the weight. -/
theorem windowMatrix_eq_or_isAbove {A : Matrix (Fin n) (Fin n) (LaurentSeries k)}
    (hA : V.IsUnitriangular b A) {N : ℕ} {p q : Fin n × Fin (2 * N)}
    (h : windowMatrix N N A p q ≠ 0) : p = q ∨ V.IsAbove b p.1 q.1 := by
  by_cases hlm : p.1 = q.1
  · refine Or.inl (Prod.ext hlm (Fin.ext ?_))
    by_contra hne
    simp only [windowMatrix, Matrix.of_apply, hlm, hA.2, HahnSeries.coeff_one] at h
    exact h (if_neg (by omega))
  · refine Or.inr ((hA.1 p.1 q.1 fun hz => h ?_).resolve_left hlm)
    simp [windowMatrix, hz]

variable {b} in
omit [NeZero (2 : k)] in
/-- A choice of columns meeting every row lies in weight below the rows, strictly unless it is the
choice of the rows themselves. -/
theorem coordWeight_sub_of_forall {A : Matrix (Fin n) (Fin n) (LaurentSeries k)}
    (hA : V.IsUnitriangular b A) {N d : ℕ} (C e : Fin d → Fin n × Fin (2 * N))
    (h : ∀ a, windowMatrix N N A (C a) (e a) ≠ 0) :
    V.coordWeight C - V.coordWeight e ∈ b.rootCone ∧
      (e ≠ C → V.coordWeight e ≠ V.coordWeight C) := by
  have hterm : ∀ a, C a = e a ∨ V.IsAbove b (C a).1 (e a).1 := fun a =>
    V.windowMatrix_eq_or_isAbove hA (h a)
  refine ⟨?_, fun hne he => ?_⟩
  · rw [coordWeight, coordWeight, ← Finset.sum_sub_distrib]
    refine sum_mem fun a _ => ?_
    rcases hterm a with h1 | h1
    · rw [h1, sub_self]; exact zero_mem _
    · exact h1.1
  · obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.1 hne
    have h1 : ∑ a, V.exps r (e a).1 < ∑ a, V.exps r (C a).1 := by
      refine Finset.sum_lt_sum (fun a _ => ?_) ⟨a₀, Finset.mem_univ _, ?_⟩
      · rcases hterm a with h1 | h1
        · rw [h1]
        · exact (h1.2 r hr).le
      · exact ((hterm a₀).resolve_left (Ne.symm ha₀)).2 r hr
    have h2 := congrArg (fun v => D.P.toLinearMap v r) he
    simp only [coordWeight, map_sum, LinearMap.sum_apply] at h2
    exact h1.ne h2

variable {u : LoopGroup k H k} {y : Y} {N d : ℕ}

/-- The minor at the positions outside the lattice of the translation is `1`. -/
theorem minors_presentation_baseCoord (hu : u ∈ D.loopUnipotent b)
    (hd : (outside N (V.exps y)).card = d) :
    minors (V.presentation u hd) (V.baseCoord hd) = 1 := by
  classical
  have hA := (V.isUnitriangular_mat b hu).2
  rw [minors, Matrix.det_apply, Finset.sum_eq_single 1]
  · simp [presentation, windowMatrix, hA.2]
  · intro σ _ hσ
    rw [Finset.prod_eq_zero_iff.2 ?_, smul_zero]
    by_contra! hne
    have h := V.coordWeight_sub_of_forall hA (fun a => V.baseCoord hd (σ a)) (V.baseCoord hd)
      fun a => hne a (Finset.mem_univ _)
    refine h.2 (fun he => hσ (Equiv.ext fun a => ?_)) ?_
    · have h2 := (congr_fun he a).symm
      exact (Finset.equivFinOfCardEq hd).symm.injective (Subtype.ext h2)
    · exact (Equiv.sum_comp σ fun a => V.χ (V.baseCoord hd a).1).symm
  · simp

/-- A non-zero minor has weight below that of the positions outside the lattice of the
translation, and equal weight only at those positions in some order. -/
theorem exists_perm_of_minors_ne_zero (hu : u ∈ D.loopUnipotent b)
    (hd : (outside N (V.exps y)).card = d) {J : Fin d → Fin n × Fin (2 * N)}
    (hJ : minors (V.presentation u hd) J ≠ 0) :
    V.coordWeight (V.baseCoord hd) - V.coordWeight J ∈ b.rootCone ∧
      (V.coordWeight J = V.coordWeight (V.baseCoord hd) →
        ∃ σ : Equiv.Perm (Fin d), J = V.baseCoord hd ∘ σ) := by
  classical
  have hA := (V.isUnitriangular_mat b hu).2
  rw [minors, Matrix.det_apply] at hJ
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
  have hne : ∀ a, windowMatrix N N (V.mat u⁻¹) (V.baseCoord hd (σ a)) (J a) ≠ 0 := fun a hz =>
    hσ (by rw [Finset.prod_eq_zero (Finset.mem_univ a) (by simpa [presentation] using hz),
      smul_zero])
  have h := V.coordWeight_sub_of_forall hA _ J hne
  have hperm : V.coordWeight (fun a => V.baseCoord hd (σ a)) = V.coordWeight (V.baseCoord hd) :=
    Equiv.sum_comp σ fun a => V.χ (V.baseCoord hd a).1
  rw [hperm] at h
  exact ⟨h.1, fun he => ⟨σ, by_contra fun hne' => h.2 hne' he⟩⟩

/-- At the weight of the translation the minors do not depend on `u`. -/
theorem minors_presentation_eq (hu : u ∈ D.loopUnipotent b)
    (hd : (outside N (V.exps y)).card = d) {J : Fin d → Fin n × Fin (2 * N)}
    (hJ : V.coordWeight J = V.coordWeight (V.baseCoord hd)) :
    minors (V.presentation u hd) J = minors (V.presentation 1 hd) J := by
  classical
  by_cases hperm : ∃ σ : Equiv.Perm (Fin d), J = V.baseCoord hd ∘ σ
  · obtain ⟨σ, rfl⟩ := hperm
    have h : ∀ {v : LoopGroup k H k}, v ∈ D.loopUnipotent b →
        minors (V.presentation v hd) (V.baseCoord hd ∘ σ) = (Equiv.Perm.sign σ : k) := by
      intro v hv
      have h1 := Matrix.det_permute' σ ((V.presentation v hd).submatrix id (V.baseCoord hd))
      rw [Matrix.submatrix_submatrix] at h1
      change Matrix.det _ = _
      rw [Function.comp_id] at h1
      rw [h1, show ((V.presentation v hd).submatrix id (V.baseCoord hd)).det =
        minors (V.presentation v hd) (V.baseCoord hd) from rfl,
        V.minors_presentation_baseCoord b hv hd, mul_one]
    rw [h hu, h (one_mem _)]
  · have h : ∀ {v : LoopGroup k H k}, v ∈ D.loopUnipotent b →
        minors (V.presentation v hd) J = 0 := fun hv => by_contra fun hne =>
      hperm ((V.exists_perm_of_minors_ne_zero b hv hd hne).2 hJ)
    rw [h hu, h (one_mem _)]

/-- The lattice of `u t^y` in a band bounds the exponents of `y`. -/
theorem exps_bound_of_inBand (hu : u ∈ D.loopUnipotent b)
    (hband : InBand N (V.lattice (u * D.tpow (ofAdd y)))) (l : Fin n) :
    -(N : ℤ) ≤ V.exps y l ∧ V.exps y l ≤ N := by
  classical
  have hA := V.isUnitriangular_mat b hu
  rw [lattice_mul, lattice_tpow] at hband
  constructor
  · have hmem : V.mat u *ᵥ Pi.single l (HahnSeries.single (V.exps y l) 1) ∈
        (monomial (V.exps y)).comap (mulVecLinear (V.mat u⁻¹)) := by
      rw [Submodule.mem_comap, mulVecLinear_apply, Matrix.mulVec_mulVec, mat_inv_mul,
        Matrix.one_mulVec]
      intro i
      rcases eq_or_ne i l with rfl | hi
      · simpa using single_mem_degreeGE (V.exps y i) (1 : k)
      · simp [hi, zero_mem]
    have h := hband.2 hmem l
    rw [Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply, hA.1.2, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, one_mul] at h
    by_contra hlt
    simpa using h _ (not_le.1 hlt)
  · have hmem : Pi.single l (HahnSeries.single (N : ℤ) 1) ∈
        (bound (N : ℤ) : Submodule k (Fin n → LaurentSeries k)) := fun i => by
      rcases eq_or_ne i l with rfl | hi
      · simpa using single_mem_degreeGE (N : ℤ) (1 : k)
      · simp [hi, zero_mem]
    have h := hband.1 hmem l
    rw [mulVecLinear_apply, Matrix.mulVec_single, Pi.smul_apply, Matrix.col_apply, hA.2.2,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, one_mul] at h
    by_contra hlt
    simpa using h _ (not_le.1 hlt)

omit [Finite ι] [D.P.IsReduced] [NeZero (2 : k)] in
/-- Elements of `N` have degree zero. -/
theorem degree_loopUnipotent (hu : u ∈ D.loopUnipotent b) : V.degree u = 0 := by
  induction hu using Subgroup.closure_induction with
  | mem x hx => obtain ⟨i, -, r, rfl⟩ := hx; exact V.degree_x i r
  | one => rw [degree, mat_one, Matrix.det_one, HahnSeries.order_one]
  | mul x z _ _ hx hz => rw [degree_mul, hx, hz, add_zero]
  | inv x _ hx => rw [degree_inv, hx, neg_zero]

variable [Infinite k] [Module.Finite ℤ X]

/-- The presentation of the window of the lattice of `u t^y`. -/
theorem presents_lattice (hu : u ∈ D.loopUnipotent b)
    (hband : InBand N (V.lattice (u * D.tpow (ofAdd y))))
    (hd : (outside N (V.exps y)).card = d) :
    Presents (V.presentation u hd) (bandWindow N (V.lattice (u * D.tpow (ofAdd y)))) := by
  have hJ : IsUnit ((V.presentation u hd).submatrix id (V.baseCoord hd)).det := by
    change IsUnit (minors _ _)
    rw [V.minors_presentation_baseCoord b hu hd]
    exact isUnit_one
  refine ⟨⟨_, hJ⟩, ?_⟩
  have hle : bandWindow N (V.lattice (u * D.tpow (ofAdd y))) ≤
      LinearMap.ker (V.presentation u hd).mulVecLin := by
    intro x hx
    rw [bandWindow, Submodule.mem_comap, lattice_mul, Submodule.mem_comap, lattice_tpow,
      mulVecLinear_apply] at hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext a
    change (windowMatrix N N (V.mat u⁻¹) *ᵥ x) (V.baseCoord hd a) = 0
    rw [windowMatrix_mulVec, mulVecLinear_apply]
    exact hx _ _ (Finset.mem_filter.1 ((Finset.equivFinOfCardEq hd).symm a).2).2
  refine Submodule.eq_of_le_of_finrank_eq hle (Nat.add_right_cancel (m := d) ?_)
  have h1 := LinearMap.finrank_range_add_finrank_ker (V.presentation u hd).mulVecLin
  obtain ⟨S, hS⟩ := exists_rightInverse hJ
  have hsurj : LinearMap.range (V.presentation u hd).mulVecLin = ⊤ :=
    LinearMap.range_eq_top.2 fun v => ⟨S *ᵥ v, by
      rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hS, Matrix.one_mulVec]⟩
  rw [hsurj, finrank_top, Module.finrank_pi, Fintype.card_fin] at h1
  have h2 := (bandWindow N (V.lattice (u * D.tpow (ofAdd y)))).finrank_quotient_add_finrank
  have h3 := V.finrank_window_lattice b hband
  have hcard := card_outside (V.exps_bound_of_inBand b hu hband)
  rw [degree_mul, V.degree_loopUnipotent b hu, zero_add, degree_tpow, ← hcard, hd,
    Nat.cast_inj] at h3
  rw [h3] at h2
  omega

end HopfAlgebra.WeightRep

namespace HopfAlgebra.WeightRep

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] {D : CellDatum k H ι X Y} {n : ℕ} (V : WeightRep D.torus n)
  (b : D.P.Base) [Finite ι] [D.P.IsReduced]

omit [Finite ι] [D.P.IsReduced] in
/-- The representative of a reflection permutes the weights. -/
theorem exists_perm_reflection (i : ι) :
    ∃ σ : Equiv.Perm (Fin n), ∀ m, V.χ m = D.P.reflection i (V.χ (σ m)) := by
  classical
  set A := V.mat (D.w i : Points k H k) with hA
  have hne : A.det ≠ 0 := fun h0 => by
    have h1 := congrArg Matrix.det (V.mat_mul_inv (D.w i : Points k H k))
    rw [Matrix.det_mul, ← hA, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  rw [Matrix.det_apply] at hne
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  refine ⟨σ, fun m => ?_⟩
  have hm : A (σ m) m ≠ 0 := fun hz => hσ (by
    rw [Finset.prod_eq_zero (f := fun l => A (σ l) l) (Finset.mem_univ m) hz, smul_zero])
  have h := congrArg (fun g => V.mat g (σ m) m) (D.w_tor i (AddMonoidAlgebra.of k X))
  simp only [mat_mul, mat_tor, Matrix.mul_diagonal, Matrix.diagonal_mul] at h
  have hw : V.mat (D.w i : Points k H (AddMonoidAlgebra k X)) (σ m) m =
      algebraMap k (AddMonoidAlgebra k X) (A (σ m) m) := by
    rw [← D.map_w (Algebra.ofId k (AddMonoidAlgebra k X)) i, map_mat]
    rfl
  simp only [hw, CellDatum.reflect, MonoidHom.comp_apply, AddMonoidAlgebra.of_apply,
    AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.single_mul_single,
    zero_add, add_zero, mul_one, one_mul] at h
  have h1 := congrArg (fun f => f.coeff) h
  simp only [AddMonoidAlgebra.coeff_single] at h1
  exact ((Finsupp.single_eq_single_iff _ _ _ _).1 h1).resolve_right (fun h' => hm h'.1) |>.1

omit [Finite ι] [D.P.IsReduced] in
/-- The form is equivariant for the reflections. -/
theorem traceForm_coreflection (i : ι) (y : Y) :
    V.traceForm (D.P.coreflection i y) = D.P.reflection i (V.traceForm y) := by
  obtain ⟨σ, hσ⟩ := V.exists_perm_reflection i
  have hadj : ∀ χ : X, D.P.toLinearMap χ (D.P.coreflection i y) =
      D.P.toLinearMap (D.P.reflection i χ) y := fun χ => by
    simp only [RootPairing.coreflection_apply, RootPairing.reflection_apply, map_sub, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply, RootPairing.root', RootPairing.coroot',
      LinearMap.flip_apply, smul_eq_mul]
    ring
  simp only [traceForm, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_zsmul]
  rw [← Equiv.sum_comp σ fun l => V.exps y l • D.P.reflection i (V.χ l)]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [exps, hadj, hσ m, RootPairing.reflection_same]

omit [Finite ι] [D.P.IsReduced] in
/-- The value of the form on a pair of equal coweights is a sum of squares. -/
theorem toLinearMap_traceForm_self (y : Y) :
    D.P.toLinearMap (V.traceForm y) y = ∑ l, V.exps y l * V.exps y l := by
  simp only [traceForm, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

omit [Finite ι] [D.P.IsReduced] in
/-- Twice the form at a coroot is a multiple of the root. -/
theorem two_smul_traceForm_coroot (i : ι) :
    (2 : ℤ) • V.traceForm (D.P.coroot i) =
      D.P.toLinearMap (V.traceForm (D.P.coroot i)) (D.P.coroot i) • D.P.root i := by
  have h := V.traceForm_coreflection i (D.P.coroot i)
  rw [RootPairing.coreflection_apply_self, map_neg, RootPairing.reflection_apply,
    eq_sub_iff_add_eq, neg_add_eq_iff_eq_add] at h
  rw [two_smul, ← h]
  rfl

/-- A combination of coroots twice whose form is a sum of simple roots is a sum of simple
coroots. -/
theorem sub_mem_corootCone_of_traceForm (hsurj : Function.Surjective D.torus) {z : Y}
    (hz : z ∈ b.corootLattice) (h : (2 : ℤ) • V.traceForm z ∈ b.rootCone) : z ∈ b.corootCone := by
  classical
  rw [RootPairing.Base.corootLattice, ← b.span_int_coroot_support,
    Fintype.mem_span_image_iff_exists_fun] at hz
  obtain ⟨c, hc⟩ := hz
  obtain ⟨e, he⟩ := b.flip.mem_corootCone_iff.1 h
  set Q : b.support → ℤ := fun i =>
    D.P.toLinearMap (V.traceForm (D.P.coroot i)) (D.P.coroot i)
  have hQ : ∀ i, 0 < Q i := fun i => by
    change 0 < D.P.toLinearMap (V.traceForm (D.P.coroot i)) (D.P.coroot i)
    rw [toLinearMap_traceForm_self]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun l _ => mul_self_nonneg _) fun h0 => ?_
    refine D.P.flip.ne_zero (i : ι) (V.exps_injective b hsurj (funext fun l => ?_))
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      fun l _ => mul_self_nonneg (V.exps (D.P.coroot i) l)).1 h0.symm l (Finset.mem_univ _)
    change V.exps (D.P.coroot i) l = _
    rw [mul_self_eq_zero.1 h2]
    exact (map_zero (D.P.toLinearMap (V.χ l))).symm
  have h2 : (2 : ℤ) • V.traceForm z = ∑ i : b.support, (c i * Q i) • D.P.root i := by
    rw [← hc, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, smul_comm, two_smul_traceForm_coroot, smul_smul]
  have h0 : ∑ i : b.support, (c i * Q i - (e i : ℤ)) • D.P.root i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
    rw [← h2, ← he]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [natCast_zsmul]
    rfl
  have h3 := Fintype.linearIndependent_iff.1 b.linearIndepOn_root _ h0
  rw [← hc]
  refine sum_mem fun i _ => ?_
  have h4 := h3 i
  have h5 : 0 ≤ c i := nonneg_of_mul_nonneg_left (by omega) (hQ i)
  rw [← Int.toNat_of_nonneg h5, natCast_zsmul]
  exact nsmul_mem (b.coroot_mem_corootCone i.2) _

end HopfAlgebra.WeightRep
