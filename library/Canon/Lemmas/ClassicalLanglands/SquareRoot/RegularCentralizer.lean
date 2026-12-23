/-
The points fixed by a regular cocharacter are those of the torus.
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.Limit
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# The centralizer of a regular cocharacter

In a group with a big cell `U⁻ × T × U⁺` over a field, let `n` be a cocharacter of `T` that is
negative on `U⁻` and positive on `U⁺`. A point fixed by `n` lies in `T`: it does so as soon as it
carries one point of the big cell into the big cell, and over an infinite field such a point
exists. So the limit map of the parabolic of `n` has values in the torus.

## Main results

* `HopfAlgebra.exists_torusPoint_eq_of_isFixed`: a fixed point is a point of the torus.
-/

noncomputable section

open WithConv Coalgebra TensorProduct

universe u

namespace HopfAlgebra

variable {k : Type*} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type*} [AddCommGroup X] {R : Type*} [CommRing R] [Algebra k R]
  {torus : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type*} {root : ι → X}
  {u : ι → (H →ₐ[k] Polynomial k)} (lneg lpos : List ι)

/-- The evaluation of functions on `U⁻ × T × U⁺` at a point. -/
def cellEval (t : Multiplicative X →* R) (a : ι → R) :
    MvPolynomial ι (AddMonoidAlgebra k X) →ₐ[k] R where
  __ := MvPolynomial.eval₂Hom (AddMonoidAlgebra.lift k R X t : _ →+* R) a
  commutes' r := by
    rw [IsScalarTower.algebraMap_apply k (AddMonoidAlgebra k X)
      (MvPolynomial ι (AddMonoidAlgebra k X)), MvPolynomial.algebraMap_eq]
    simpa using AlgHom.commutes (AddMonoidAlgebra.lift k R X t) r

@[simp]
theorem cellEval_X (t : Multiplicative X →* R) (a : ι → R) (i : ι) :
    cellEval (k := k) t a (MvPolynomial.X i) = a i := by
  simp [cellEval]

@[simp]
theorem cellEval_C (t : Multiplicative X →* R) (a : ι → R) (p : AddMonoidAlgebra k X) :
    cellEval (k := k) t a (MvPolynomial.C p) = AddMonoidAlgebra.lift k R X t p := by
  simp [cellEval]

variable (torus u) in
/-- The point `u⁻ t u⁺` of the big cell with coordinates `(t, a)`. -/
def cellPoint (t : Multiplicative X →* R) (a : ι → R) : Points k H R :=
  (lneg.map fun i ↦ rootPoint (u i) (a i)).prod *
    torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t *
    (lpos.map fun i ↦ rootPoint (u i) (a i)).prod

/-- A point of the big cell is the image of its coordinates under the big cell map. -/
theorem toAlgHom_cellPoint (t : Multiplicative X →* R) (a : ι → R) :
    (cellPoint torus u lneg lpos t a).toAlgHom = (cellEval t a).comp
      (bigCellMap (torus : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos) := by
  suffices cellPoint torus u lneg lpos t a = Points.ofAlgHom k H ((cellEval t a).comp
      (bigCellMap (torus : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos)) by
    rw [this, Points.toAlgHom_ofAlgHom]
  rw [bigCellMap, ← Points.pointsMap_ofAlgHom]
  erw [Points.ofAlgHom_toAlgHom]
  rw [map_mul, map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map,
    pointsMap_torusPoint, cellPoint]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg List.prod ?_) ?_) (congrArg List.prod ?_)
  · exact List.map_congr_left fun i _ ↦ by simp [pointsMap_rootPoint]
  · congr 1
    ext x
    simp
  · exact List.map_congr_left fun i _ ↦ by simp [pointsMap_rootPoint]

variable {lneg lpos}

/-- A point at which the function cutting out the big cell is invertible lies in the big cell. -/
theorem exists_cellPoint_eq {f : H}
    (hinj : Function.Injective (bigCellMap (torus : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos))
    (hf : IsUnit (bigCellMap (torus : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos f))
    (hsurj : ∀ p, ∃ (h : H) (n : ℕ),
      p * bigCellMap (torus : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos f ^ n =
        bigCellMap (torus : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos h)
    (g : Points k H R) (hg : IsUnit (g.toAlgHom f)) :
    ∃ t a, cellPoint torus u lneg lpos t a = g := by
  set m := bigCellMap (torus : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos with hm
  let _ : Algebra H (MvPolynomial ι (AddMonoidAlgebra k X)) := m.toRingHom.toAlgebra
  have : IsLocalization.Away f (MvPolynomial ι (AddMonoidAlgebra k X)) := by
    refine IsLocalization.Away.mk f hf (fun p ↦ ?_) (fun p q h ↦ ⟨0, ?_⟩)
    · obtain ⟨h, n, hn⟩ := hsurj p
      exact ⟨n, h, hn⟩
    · simpa using hinj h
  let ψ : MvPolynomial ι (AddMonoidAlgebra k X) →+* R :=
    IsLocalization.Away.lift f (g := (g.toAlgHom : H →+* R)) hg
  have hψ : ∀ x, ψ (m x) = g.toAlgHom x := fun x ↦
    IsLocalization.Away.lift_eq f (g := (g.toAlgHom : H →+* R)) hg x
  have hψk : ∀ r : k, ψ (algebraMap k _ r) = algebraMap k R r := fun r ↦ by
    rw [← m.commutes, hψ, AlgHom.commutes]
  let ψ' : MvPolynomial ι (AddMonoidAlgebra k X) →ₐ[k] R := ⟨ψ, hψk⟩
  let t : Multiplicative X →* R :=
    ((ψ'.toRingHom.comp MvPolynomial.C : AddMonoidAlgebra k X →+* R) : _ →* R).comp
      (AddMonoidAlgebra.of k X)
  refine ⟨t, fun i ↦ ψ' (MvPolynomial.X i), Points.toAlgHom_injective ?_⟩
  have key : cellEval t (fun i ↦ ψ' (MvPolynomial.X i)) = ψ' := by
    refine MvPolynomial.algHom_ext' (algHom_ext_single fun x ↦ ?_) fun i ↦ cellEval_X _ _ i
    simp [t]
  rw [toAlgHom_cellPoint, key]
  exact AlgHom.ext hψ

/-- The point with coordinates `(t, 0)` is the point `t` of the torus. -/
theorem cellPoint_zero (hu : ∀ i, IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k X) (root i) (u i))
    (t : Multiplicative X →* R) :
    cellPoint torus u lneg lpos t 0 = torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t := by
  have h1 : ∀ l : List ι, (l.map fun i ↦ rootPoint (u i) ((0 : ι → R) i)).prod = 1 := fun l ↦
    List.prod_eq_one fun g hg ↦ by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hg
      exact (hu i).rootPoint_zero
  rw [cellPoint, h1, h1, one_mul, mul_one]

variable {n : X →+ ℤ}
  (hu : ∀ i, IsRootHom (torus : H →ₐ[k] AddMonoidAlgebra k X) (root i) (u i))
  (hneg : ∀ i ∈ lneg, n (root i) < 0) (hpos : ∀ i ∈ lpos, 0 < n (root i))

include hu hneg hpos in
/-- A fixed point that carries a point of the big cell into the big cell lies in the torus. -/
theorem exists_torusPoint_eq_of_mul_cellPoint {z : Points k H R} (hz : IsFixed torus n z)
    {t s : Multiplicative X →* R} {a b : ι → R}
    (h : z * cellPoint torus u lneg lpos t a = cellPoint torus u lneg lpos s b) :
    ∃ v, torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) v = z := by
  set N := (lneg.map fun i ↦ rootPoint (u i) (a i)).prod
  set P := (lpos.map fun i ↦ rootPoint (u i) (a i)).prod
  set N' := (lneg.map fun i ↦ rootPoint (u i) (b i)).prod
  set P' := (lpos.map fun i ↦ rootPoint (u i) (b i)).prod
  have hN : ∀ c : ι → R,
      HasLimit torus (-n) (lneg.map fun i ↦ rootPoint (u i) (c i)).prod 1 := fun c ↦
    hasLimit_list_prod fun g hg ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      exact (hu i).hasLimit_rootPoint (by simpa using hneg i hi) _
  have hP : ∀ c : ι → R,
      HasLimit torus n (lpos.map fun i ↦ rootPoint (u i) (c i)).prod 1 := fun c ↦
    hasLimit_list_prod fun g hg ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      exact (hu i).hasLimit_rootPoint (hpos i hi) _
  set ts := torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) s
  set tt := torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t
  replace h : z * (N * tt * P) = N' * ts * P' := h
  have heq : N'⁻¹ * (z * N * z⁻¹) = ts * P' * P⁻¹ * tt⁻¹ * z⁻¹ := by
    have h' : z = N' * ts * P' * P⁻¹ * tt⁻¹ * N⁻¹ := by rw [← h]; group
    conv_lhs => rw [h']
    rw [h']
    group
  have hl' : HasLimit torus (-n) (N'⁻¹ * (z * N * z⁻¹)) 1 := by
    simpa using (hN b).inv.mul ((hN a).conj_of_isFixed hz.neg)
  have hl : HasLimit torus n (N'⁻¹ * (z * N * z⁻¹)) (ts * tt⁻¹ * z⁻¹) := by
    rw [heq]
    simpa using ((((isFixed_torusPoint s).hasLimit.mul (hP b)).mul (hP a).inv).mul
      (isFixed_torusPoint t).hasLimit.inv).mul hz.hasLimit.inv
  obtain ⟨h1, h2, -⟩ := hl.eq_of_neg hl'
  have hts : ts * tt⁻¹ * z⁻¹ = 1 := h1.symm.trans h2
  let t' : Multiplicative X →* R := t.comp invMonoidHom
  have ht' : tt⁻¹ = torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t' := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← torusPoint_mul, ← torusPoint_one torus]
    congr 1
    refine MonoidHom.ext fun x ↦ ?_
    show t x * t x⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]
  refine ⟨s * t', ?_⟩
  rw [torusPoint_mul, ← ht']
  exact mul_inv_eq_one.mp hts

omit lneg lpos in
/-- Over an infinite field the characters of a lattice separate its group algebra. -/
theorem eq_zero_of_forall_lift {K : Type*} [Field K] [Infinite K]
    (hsep : ∀ x : X, x ≠ 0 → ∃ φ : X →+ ℤ, φ x ≠ 0) {c : AddMonoidAlgebra K X}
    (h : ∀ t : Multiplicative X →* K, AddMonoidAlgebra.lift K K X t c = 0) : c = 0 := by
  classical
  let χ : X → ((Multiplicative X →* K) →* K) := fun x ↦
    { toFun := fun s ↦ s (Multiplicative.ofAdd x), map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  have hχ : Function.Injective χ := fun x y hxy ↦ by
    by_contra hne
    obtain ⟨φ, hφ⟩ := hsep (x - y) (sub_ne_zero.mpr hne)
    obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset
      (insert 0 (Polynomial.nthRoots (φ (x - y)).natAbs (1 : K)).toFinset)
    simp only [Finset.mem_insert, Multiset.mem_toFinset, not_or,
      Polynomial.mem_nthRoots (Int.natAbs_pos.mpr hφ)] at hv
    let s : Multiplicative X →* K :=
      (Units.coeHom K).comp ((zpowersHom Kˣ (Units.mk0 v hv.1)).comp φ.toMultiplicative)
    have hs : v ^ φ x = v ^ φ y := by
      simpa [χ, s] using DFunLike.congr_fun hxy s
    have h1 : v ^ φ (x - y) = 1 := by
      rw [map_sub, zpow_sub₀ hv.1, hs, div_self (zpow_ne_zero _ hv.1)]
    refine hv.2 ?_
    rcases Int.natAbs_eq (φ (x - y)) with he | he
    · rwa [he, zpow_natCast] at h1
    · rwa [he, zpow_neg, inv_eq_one, zpow_natCast] at h1
  have hind := (linearIndependent_monoidHom (Multiplicative X →* K) K).comp χ hχ
  refine AddMonoidAlgebra.coeff_injective ?_
  refine (linearIndependent_iff.mp hind) c.coeff (funext fun s ↦ ?_)
  rw [Finsupp.linearCombination_apply, Pi.zero_apply, ← h s, AddMonoidAlgebra.lift_apply,
    Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  rfl

omit lneg lpos in
/-- Over an infinite field the points of a torus times an affine space separate its functions. -/
theorem eq_zero_of_forall_eval {K : Type*} [Field K] [Infinite K]
    (hsep : ∀ x : X, x ≠ 0 → ∃ φ : X →+ ℤ, φ x ≠ 0) {p : MvPolynomial ι (AddMonoidAlgebra K X)}
    (h : ∀ (t : Multiplicative X →* K) (a : ι → K),
      MvPolynomial.eval₂ (AddMonoidAlgebra.lift K K X t : AddMonoidAlgebra K X →+* K) a p = 0) :
    p = 0 := by
  refine MvPolynomial.ext _ _ fun d ↦ ?_
  rw [MvPolynomial.coeff_zero]
  refine eq_zero_of_forall_lift hsep fun t ↦ ?_
  have hp : MvPolynomial.map (AddMonoidAlgebra.lift K K X t : AddMonoidAlgebra K X →+* K) p = 0 :=
    MvPolynomial.funext fun a ↦ by rw [MvPolynomial.eval_map, h t a, map_zero]
  have := congrArg (MvPolynomial.coeff d) hp
  rwa [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this

/-- Over an infinite field, every point carries some point of the big cell to a point where the
function `f` cutting out the cell does not vanish. -/
theorem exists_mul_cellPoint_apply_ne_zero {K : Type*} [Field K] [Infinite K] [Algebra k K]
    (hsep : ∀ x : X, x ≠ 0 → ∃ φ : X →+ ℤ, φ x ≠ 0) {f : H} (hf : counit (R := k) f ≠ 0)
    (hinj : Function.Injective (bigCellMap (torus : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos))
    (z : Points k H K) :
    ∃ t a, (z * cellPoint torus u lneg lpos t a).toAlgHom f ≠ 0 := by
  classical
  by_contra! hc
  let e := Module.Free.chooseBasis k K
  let y : K ⊗[k] H := Algebra.TensorProduct.map z.toAlgHom (AlgHom.id k H) (comul f)
  let h := TensorProduct.equivFinsuppOfBasisLeft e y
  have hy : ∀ x : Points k H K,
      (z * x).toAlgHom f = h.sum fun j c ↦ e j * x.toAlgHom c := by
    intro x
    have h1 : (z * x).toAlgHom f =
        Algebra.TensorProduct.lift (AlgHom.id k K) x.toAlgHom (fun _ _ ↦ .all ..) y := by
      show ((z : WithConv (H →ₐ[k] K)) * x).ofConv f = _
      rw [AlgHom.convMul_apply]
      have hcomp : (Algebra.TensorProduct.lift (AlgHom.id k K) x.toAlgHom
          (fun _ _ ↦ .all ..)).comp (Algebra.TensorProduct.map z.toAlgHom (AlgHom.id k H)) =
          Algebra.TensorProduct.lift z.toAlgHom x.toAlgHom (fun _ _ ↦ .all ..) := by
        ext <;> simp
      rw [← AlgHom.comp_apply, hcomp]
      rfl
    rw [h1]
    conv_lhs => rw [← (TensorProduct.equivFinsuppOfBasisLeft e).symm_apply_apply y]
    rw [TensorProduct.equivFinsuppOfBasisLeft_symm_apply, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [h]
  -- the translate as a function on the big cell over `K`
  let φ : MvPolynomial ι (AddMonoidAlgebra k X) →+* MvPolynomial ι (AddMonoidAlgebra K X) :=
    MvPolynomial.map (AddMonoidAlgebra.mapRingHom X (algebraMap k K))
  let m := bigCellMap (torus : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos
  let F := ∑ j ∈ h.support, MvPolynomial.C (AddMonoidAlgebra.single (0 : X) (e j)) * φ (m (h j))
  have hF : F = 0 := by
    refine eq_zero_of_forall_eval hsep fun t a ↦ ?_
    have := hc t a
    rw [hy, toAlgHom_cellPoint, Finsupp.sum] at this
    rw [MvPolynomial.eval₂_sum]
    refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) this
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_map]
    congr 1
    · simp
    · rw [AlgHom.comp_apply]
      refine congrArg (fun ψ : AddMonoidAlgebra k X →+* K ↦ MvPolynomial.eval₂ ψ a (m (h j))) ?_
      exact AddMonoidAlgebra.ringHom_ext (fun r ↦ by simp [Algebra.smul_def]) (fun x ↦ by simp)
  have hzero : h = 0 := by
    ext j
    by_contra hj
    rw [Finsupp.zero_apply] at hj
    have hm : m (h j) ≠ 0 := fun h0 ↦ hj (hinj (by rw [h0, map_zero]))
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.mp hm
    obtain ⟨x, hx⟩ : ∃ x, (MvPolynomial.coeff d (m (h j))).coeff x ≠ 0 := by
      by_contra! h0
      exact hd (AddMonoidAlgebra.coeff_injective (Finsupp.ext h0))
    have := congrArg (fun p ↦ (MvPolynomial.coeff d p).coeff x) hF
    simp only [F, φ, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
      MvPolynomial.coeff_zero, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_zero,
      Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.zero_apply] at this
    have hlin : ∑ i ∈ h.support, (MvPolynomial.coeff d (m (h i))).coeff x • e i = 0 := by
      refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) this
      simp [Algebra.smul_def, mul_comm]
    exact hx (linearIndependent_iff'.mp e.linearIndependent _ _ hlin j
      (Finsupp.mem_support_iff.mpr hj))
  have h1 := hy z⁻¹
  rw [mul_inv_cancel, hzero, Finsupp.sum_zero_index, Points.toAlgHom_one_apply] at h1
  exact hf ((map_eq_zero (algebraMap k K)).mp h1)

include hu hneg hpos in
/-- In a group with a big cell, a point fixed by a regular cocharacter is a point of the
torus. -/
theorem exists_torusPoint_eq_of_isFixed {R : Type*} [CommRing R] [Algebra k R]
    (hsep : ∀ x : X, x ≠ 0 → ∃ φ : X →+ ℤ, φ x ≠ 0)
    (hcell : IsDenseBasicOpenImmersion
      (bigCellMap (torus : H →ₐ[k] AddMonoidAlgebra k X) u lneg lpos))
    {g : Points k H R} (hg : IsFixed torus n g) :
    ∃ t, torusPoint (torus : H →ₐ[k] AddMonoidAlgebra k X) t = g := by
  obtain ⟨hinj, f, hf, hsurj⟩ := hcell
  have hε : counit (R := k) f ≠ 0 := by
    have h1 := (hf.map (cellEval (k := k) (1 : Multiplicative X →* k) (0 : ι → k)))
    rw [← AlgHom.comp_apply, ← toAlgHom_cellPoint] at h1
    have h2 : cellPoint torus u lneg lpos (1 : Multiplicative X →* k) (0 : ι → k) = 1 := by
      rw [cellPoint_zero hu, torusPoint_one]
    rw [h2, Points.toAlgHom_one_apply] at h1
    simpa using h1.ne_zero
  have hunit : IsUnit (g.toAlgHom f) := by
    by_contra hnot
    obtain ⟨M, hM, hmem⟩ := exists_max_ideal_of_mem_nonunits hnot
    let _ : Field (R ⧸ M) := Ideal.Quotient.field M
    let φ : R →ₐ[k] AlgebraicClosure (R ⧸ M) :=
      (IsScalarTower.toAlgHom k (R ⧸ M) (AlgebraicClosure (R ⧸ M))).comp
        (Ideal.Quotient.mkₐ k M)
    set z := pointsMap k H φ g
    obtain ⟨t, a, hta⟩ := exists_mul_cellPoint_apply_ne_zero hsep hε hinj z
    obtain ⟨s, b, hsb⟩ := exists_cellPoint_eq hinj hf hsurj
      (z * cellPoint torus u lneg lpos t a) hta.isUnit
    obtain ⟨v, hv⟩ := exists_torusPoint_eq_of_mul_cellPoint hu hneg hpos (hg.map φ) hsb.symm
    have h1 := (hf.map (cellEval (k := k) v (0 : ι → AlgebraicClosure (R ⧸ M))))
    rw [← AlgHom.comp_apply, ← toAlgHom_cellPoint, cellPoint_zero hu, hv, Points.toAlgHom_pointsMap, AlgHom.comp_apply, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero] at h1
    exact not_isUnit_zero h1
  obtain ⟨t, a, hta⟩ := exists_cellPoint_eq hinj hf hsurj g hunit
  refine exists_torusPoint_eq_of_mul_cellPoint hu hneg hpos hg (t := 1) (a := 0) (s := t)
    (b := a) ?_
  rw [hta, cellPoint_zero hu, torusPoint_one, mul_one]

end HopfAlgebra
