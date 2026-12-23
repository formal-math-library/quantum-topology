/-
The torsion of a based complex of length three with split top differential and vanishing
Euler count.
-/
import Canon.Lemmas.Torsion.EulerCount
import Canon.Lemmas.Torsion.ModelComplex
import Mathlib.LinearAlgebra.Dimension.Localization

/-!
# The torsion of a complex of length three from its homology in degrees `0` and `1`

Let `D` be a complex of based free modules over a domain `R`, zero above degree `3`, whose ranks
have alternating sum zero and whose top differential has a left inverse, as for the equivariant
chains of a compact 3-manifold with boundary tori.  If `H₀(D)` is `R / a` with `a ≠ 0` and
`H₁(D)` is the cokernel of a square matrix `P`, then the torsion over a field containing `R` is
`det P / a` up to a unit of `R`, also when `det P = 0`: then the complex over the field is not
acyclic and the torsion is zero, and otherwise `D` has no homology above degree `1`.

* `Matrix.exists_mul_eq_one_of_one_mem_span_range_det`: a left inverse from unimodular minors.
* `Torsion.exists_leftInverse_d_of_one_mem_span_range_det`: the same for a differential.
* `Torsion.exists_unit_acyclicTorsion_extendScalars_eq_det_div_of_leftInverse`: the torsion.
-/

open CategoryTheory

namespace Matrix

/-- A matrix whose maximal minors, with as many rows as it has columns, generate the unit ideal
has a left inverse. -/
theorem exists_mul_eq_one_of_one_mem_span_range_det {R : Type*} [CommRing R] {p q : ℕ}
    (A : Matrix (Fin p) (Fin q) R)
    (h : (1 : R) ∈ Ideal.span (Set.range fun s : Fin q → Fin p => (A.submatrix s id).det)) :
    ∃ L : Matrix (Fin q) (Fin p) R, L * A = 1 := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 h
  refine ⟨∑ s : Fin q → Fin p, c s •
    ((A.submatrix s id).adjugate * (1 : Matrix (Fin p) (Fin p) R).submatrix s id), ?_⟩
  have hsel : ∀ s : Fin q → Fin p,
      (1 : Matrix (Fin p) (Fin p) R).submatrix s id * A = A.submatrix s id := fun s => by
    ext i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (s i)]
    · simp [Matrix.one_apply]
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  rw [Matrix.sum_mul]
  simp only [Matrix.smul_mul, Matrix.mul_assoc, hsel, Matrix.adjugate_mul, smul_smul]
  rw [← Finset.sum_smul]
  have hc' : ∑ s : Fin q → Fin p, c s * (A.submatrix s id).det = 1 := by simpa using hc
  rw [hc', one_smul]

end Matrix

namespace Torsion

variable {R : Type} [CommRing R] {K : Type} [Field K] (ι : R →+* K)
  (D : ChainComplex (ModuleCat.{0} R) ℕ)

/-- A differential whose matrix has maximal minors generating the unit ideal has a left
inverse. -/
theorem exists_leftInverse_d_of_one_mem_span_range_det {N : ℕ → ℕ}
    (c : ∀ i, Module.Basis (Fin (N i)) R (D.X i)) (i : ℕ)
    (h : (1 : R) ∈ Ideal.span (Set.range fun s : Fin (N (i + 1)) → Fin (N i) =>
      ((basisMatrix D c i).submatrix s id).det)) :
    ∃ L : D.X i →ₗ[R] D.X (i + 1), ∀ x, L ((D.d (i + 1) i).hom x) = x := by
  obtain ⟨L, hL⟩ := Matrix.exists_mul_eq_one_of_one_mem_span_range_det _ h
  refine ⟨Matrix.toLin (c i) (c (i + 1)) L, fun x => ?_⟩
  have h' : Matrix.toLin (c i) (c (i + 1)) L ∘ₗ (D.d (i + 1) i).hom = LinearMap.id := by
    rw [← Matrix.toLin_toMatrix (c (i + 1)) (c i) (D.d (i + 1) i).hom, ← Matrix.toLin_mul, show
      LinearMap.toMatrix (c (i + 1)) (c i) (D.d (i + 1) i).hom = basisMatrix D c i from rfl, hL,
      Matrix.toLin_one]
  exact LinearMap.congr_fun h' x

/-- If `a` kills the homology in degree `0`, every multiple by `a` of a chain of degree `0` is a
boundary. -/
private theorem exists_d_eq_smul_zero (a : R) (h : ∀ ξ : D.homology 0, a • ξ = 0) (x : D.X 0) :
    ∃ w, (D.d 1 0).hom w = a • x := by
  obtain ⟨y, rfl⟩ := exists_cycle_zero D x
  have h1 := h ((D.homologyπ 0).hom y)
  rw [← map_smul, homologyπ_eq_zero_iff, map_smul] at h1
  exact h1

/-- If `b` kills the homology in degree `i + 1`, every multiple by `b` of a cycle of degree
`i + 1` is a boundary. -/
private theorem exists_d_eq_smul_succ (i : ℕ) (b : R) (h : ∀ ξ : D.homology (i + 1), b • ξ = 0)
    (x : D.X (i + 1)) (hx : (D.d (i + 1) i).hom x = 0) :
    ∃ w, (D.d (i + 1 + 1) (i + 1)).hom w = b • x := by
  obtain ⟨y, rfl⟩ := exists_cycle_of_d_eq_zero D i x hx
  have h1 := h ((D.homologyπ (i + 1)).hom y)
  rw [← map_smul, homologyπ_eq_zero_iff, map_smul] at h1
  exact h1

/-- A degree in which every cycle is a boundary has no homology. -/
private theorem subsingleton_homology_succ (i : ℕ)
    (h : ∀ x, (D.d (i + 1) i).hom x = 0 → ∃ w, (D.d (i + 1 + 1) (i + 1)).hom w = x) :
    Subsingleton (D.homology (i + 1)) := by
  refine subsingleton_of_forall_eq 0 fun ξ => ?_
  obtain ⟨y, rfl⟩ := homologyπ_surjective D (i + 1) ξ
  rw [homologyπ_eq_zero_iff]
  exact h _ (d_iCycles_apply D (i + 1) i y)

/-- The determinant of a square presentation matrix kills the module. -/
private theorem det_smul_quotient_eq_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) R)
    (v : (Fin n → R) ⧸ LinearMap.range P.mulVecLin) : P.det • v = 0 := by
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  exact ⟨P.adjugate.mulVec v, by
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec]⟩

variable [IsDomain R] {N : ℕ → ℕ} (c : ∀ i, Module.Basis (Fin (N i)) R (D.X i))

include c in
/-- With the determinant of the presentation not zero, the complex has no homology above degree
`1`. -/
private theorem subsingleton_homology_of_leftInverse (hN : ∀ i, 3 < i → N i = 0)
    (hχ : N 0 + N 2 = N 1 + N 3) (b : R) (hb : b ≠ 0)
    (h1 : ∀ x : D.X 1, (D.d 1 0).hom x = 0 → ∃ w, (D.d 2 1).hom w = b • x)
    (L : D.X 2 →ₗ[R] D.X 3) (hL : ∀ x, L ((D.d 3 2).hom x) = x) (i : ℕ) (hi : 2 ≤ i) :
    Subsingleton (D.homology i) := by
  have hfree : ∀ i, Module.Free R (D.X i) := fun i => Module.Free.of_basis (c i)
  have hfin : ∀ i, Module.Finite R (D.X i) := fun i => Module.Finite.of_basis (c i)
  have hr : ∀ i, Module.finrank R (D.X i) = N i := fun i => by
    rw [Module.finrank_eq_card_basis (c i), Fintype.card_fin]
  have h4 : ∀ i, 3 < i → Subsingleton (D.X i) := fun i hi => by
    have : IsEmpty (Fin (N i)) := by rw [hN i hi]; exact Fin.isEmpty
    exact (c i).repr.toEquiv.injective.subsingleton
  match i, hi with
  | j + 4, _ =>
    refine subsingleton_homology_succ D (j + 3) fun x _ => ⟨0, ?_⟩
    have := h4 (j + 3 + 1) (by omega)
    exact Subsingleton.elim _ _
  | 3, _ =>
    refine subsingleton_homology_succ D 2 fun x hx => ⟨0, ?_⟩
    rw [map_zero, ← hL x, hx, map_zero]
  | 2, _ =>
    refine subsingleton_homology_succ D 1 fun z hz => ⟨L z, ?_⟩
    by_contra hne
    set z' := z - (D.d 3 2).hom (L z) with hz'
    have hz0 : z' ≠ 0 := fun h => hne (sub_eq_zero.1 h).symm
    have hdd : ∀ y, (D.d 2 1).hom ((D.d 3 2).hom y) = 0 := fun y => by
      have h := D.d_comp_d 3 2 1
      exact congrArg (fun φ => φ.hom y) h
    have hz'' : (D.d 2 1).hom z' = 0 := by rw [hz', map_sub, hz, hdd, sub_zero]
    have hLz : L z' = 0 := by rw [hz', map_sub, hL, sub_self]
    let d₁ := (D.d 1 0).hom
    let d₂ := (D.d 2 1).hom
    let Φ : (D.X 3 × R) →ₗ[R] LinearMap.ker d₂ :=
      ((D.d 3 2).hom.coprod (LinearMap.toSpanSingleton R _ z')).codRestrict _ fun y => by
        simp only [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply,
          map_add, map_smul, d₂, hdd, hz'', smul_zero, add_zero]
    have hΦ : Function.Injective Φ := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨y, r⟩ hy
      have h := congrArg Subtype.val hy
      simp only [Φ, LinearMap.codRestrict_apply, LinearMap.coprod_apply,
        LinearMap.toSpanSingleton_apply, ZeroMemClass.coe_zero] at h
      have hy0 : y = 0 := by
        have h' := congrArg L h
        rwa [map_add, map_smul, hL, hLz, smul_zero, add_zero, map_zero] at h'
      rw [hy0, map_zero, zero_add, smul_eq_zero] at h
      exact Prod.ext hy0 (h.resolve_right hz0)
    have e3 : N 3 + 1 ≤ Module.finrank R (LinearMap.ker d₂) := by
      have : Module.Finite R (D.X 3) := hfin 3
      have : Module.Free R (D.X 3) := hfree 3
      have : Module.Finite R (D.X 2) := hfin 2
      have : Module.Finite R (D.X 3 × R) :=
        Module.Finite.of_basis ((c 3).prod (Module.Basis.singleton Unit R))
      have h := LinearMap.rank_le_of_injective Φ hΦ
      rw [← Module.finrank_eq_rank, ← Submodule.finrank_eq_rank, Nat.cast_le,
        Module.finrank_prod, hr, Module.finrank_self] at h
      exact h
    have e2 : Module.finrank R (LinearMap.range d₂) + Module.finrank R (LinearMap.ker d₂) =
        N 2 := by
      rw [← d₂.quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank, hr]
    have e1 : Module.finrank R (LinearMap.range d₁) + Module.finrank R (LinearMap.ker d₁) =
        N 1 := by
      rw [← d₁.quotKerEquivRange.finrank_eq, Submodule.finrank_quotient_add_finrank, hr]
    have f1 : Module.finrank R (LinearMap.range d₁) ≤ N 0 :=
      (Submodule.finrank_le _).trans_eq (hr 0)
    have f2 : Module.finrank R (LinearMap.ker d₁) ≤ Module.finrank R (LinearMap.range d₂) := by
      let Ψ : LinearMap.ker d₁ →ₗ[R] LinearMap.range d₂ :=
        (b • (LinearMap.ker d₁).subtype).codRestrict _ fun x => h1 _ x.2
      have h := LinearMap.rank_le_of_injective Ψ fun x y hxy =>
        Subtype.ext (smul_right_injective _ hb (congrArg Subtype.val hxy))
      rwa [← Submodule.finrank_eq_rank, ← Submodule.finrank_eq_rank, Nat.cast_le] at h
    omega

include c in
/-- With the determinant of the presentation zero, the complex over the field is not acyclic. -/
private theorem not_acyclic_of_det_eq_zero (hι : Function.Injective ι) (a : R) (ha : a ≠ 0)
    {n : ℕ} (P : Matrix (Fin n) (Fin n) R) (hP : P.det = 0)
    (h0 : ∀ x : D.X 0, ∃ w, (D.d 1 0).hom w = a • x)
    (h1 : Nonempty (D.homology 1 ≃ₗ[R] (Fin n → R) ⧸ LinearMap.range P.mulVecLin)) :
    ¬ (ExtendScalars.complex ι D).Acyclic := by
  classical
  intro hac
  obtain ⟨e⟩ := h1
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hP
  let g : ((Fin n → R) ⧸ LinearMap.range P.mulVecLin) →ₗ[R] R :=
    Submodule.liftQ _ (dotProductBilin R R v) fun x hx => by
      obtain ⟨y, rfl⟩ := hx
      rw [LinearMap.mem_ker]
      change v ⬝ᵥ P.mulVec y = 0
      rw [Matrix.dotProduct_mulVec, hv, zero_dotProduct]
  obtain ⟨ξ, hξ⟩ : ∃ ξ, g (e ξ) ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv0
    refine ⟨e.symm (Submodule.Quotient.mk (Pi.single j 1)), ?_⟩
    rw [LinearEquiv.apply_symm_apply]
    change v ⬝ᵥ Pi.single j 1 ≠ 0
    rwa [dotProduct_single, mul_one]
  -- a functional on the chains of degree `1` that extends a multiple of `g`
  choose s₀ hs₀ using h0
  let s : D.X 0 →ₗ[R] D.X 1 := (c 0).constr R fun j => s₀ (c 0 j)
  have hs : ∀ x, (D.d 1 0).hom (s x) = a • x := by
    intro x
    have h : (D.d 1 0).hom ∘ₗ s = a • LinearMap.id := (c 0).ext fun j => by
      rw [LinearMap.comp_apply, Module.Basis.constr_basis, hs₀, LinearMap.smul_apply,
        LinearMap.id_apply]
    exact LinearMap.congr_fun h x
  let q : D.X 1 →ₗ[R] LinearMap.ker (D.d 1 0).hom :=
    (a • LinearMap.id - s ∘ₗ (D.d 1 0).hom).codRestrict _ fun x => by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.comp_apply, hs,
        LinearMap.smul_apply, LinearMap.id_apply, map_smul, sub_self]
  choose cyc hcyc using fun x : LinearMap.ker (D.d 1 0).hom =>
    exists_cycle_of_d_eq_zero D 0 x x.2
  let lift : LinearMap.ker (D.d 1 0).hom →ₗ[R] D.cycles 1 :=
    { toFun := cyc
      map_add' := fun x y => iCycles_injective D 1 (by simp [hcyc])
      map_smul' := fun r x => iCycles_injective D 1 (by simp [hcyc]) }
  let G : D.X 1 →ₗ[R] R := g ∘ₗ e.toLinearMap ∘ₗ (D.homologyπ 1).hom ∘ₗ lift ∘ₗ q
  obtain ⟨y, rfl⟩ := homologyπ_surjective D 1 ξ
  have hGy : G ((D.iCycles 1).hom y) = a * g (e ((D.homologyπ 1).hom y)) := by
    have hq : lift (q ((D.iCycles 1).hom y)) = a • y := iCycles_injective D 1 (by
      refine (hcyc _).trans ?_
      rw [map_smul]
      change a • (D.iCycles 1).hom y - s ((D.d 1 0).hom ((D.iCycles 1).hom y)) = _
      rw [d_iCycles_apply, map_zero, sub_zero])
    change g (e ((D.homologyπ 1).hom (lift (q _)))) = _
    rw [hq, map_smul, map_smul, map_smul, smul_eq_mul]
  have hGd : ∀ w, G ((D.d 2 1).hom w) = 0 := fun w => by
    have hq : (D.homologyπ 1).hom (lift (q ((D.d 2 1).hom w))) = 0 := by
      rw [homologyπ_eq_zero_iff]
      refine ⟨a • w, ?_⟩
      refine Eq.trans ?_ (hcyc _).symm
      rw [map_smul]
      change _ = a • (D.d 2 1).hom w - s ((D.d 1 0).hom ((D.d 2 1).hom w))
      have h := congrArg (fun φ => φ.hom w) (D.d_comp_d 2 1 0)
      rw [show (D.d 1 0).hom ((D.d 2 1).hom w) = 0 from h, map_zero, sub_zero]
    change g (e ((D.homologyπ 1).hom _)) = 0
    refine (congrArg (fun t => g (e t)) hq).trans ?_
    rw [map_zero, map_zero]
  -- over the field the cycle would be a boundary, on which the functional vanishes
  let _ : Algebra R K := ι.toAlgebra
  let Gι : D.X 1 →ₗ[R] K := Algebra.linearMap R K ∘ₗ G
  let GK : ExtendScalars ι (D.X 1) →ₗ[K] K :=
    ExtendScalars.lift ι Gι.toAddMonoidHom fun r m => by
      change Algebra.linearMap R K (G (r • m)) = ι r • Algebra.linearMap R K (G m)
      rw [map_smul, map_smul, smul_eq_mul, Algebra.smul_def]
      rfl
  have hcl : ((ExtendScalars.complex ι D).d 1 0).hom (ExtendScalars.mk ι ((D.iCycles 1).hom y)) =
      0 := by
    change ExtendScalars.map ι (D.d 1 0).hom _ = 0
    rw [ExtendScalars.map_mk, d_iCycles_apply, map_zero]
  have hmem : ExtendScalars.mk ι ((D.iCycles 1).hom y) ∈
      LinearMap.range ((ExtendScalars.complex ι D).d 2 1).hom := by
    rw [range_d_succ_of_acyclic hac 0]
    exact hcl
  obtain ⟨W, hW⟩ := hmem
  have hGK : GK ∘ₗ ExtendScalars.map ι (D.d 2 1).hom = 0 := ExtendScalars.hom_ext ι fun w => by
    rw [LinearMap.comp_apply, ExtendScalars.map_mk, ExtendScalars.lift_mk]
    change Algebra.linearMap R K (G _) = _
    rw [hGd, map_zero, LinearMap.zero_apply]
  have h := congrArg GK hW
  rw [show GK (((ExtendScalars.complex ι D).d 2 1).hom W) = 0 from LinearMap.congr_fun hGK W,
    ExtendScalars.lift_mk] at h
  change 0 = ι (G ((D.iCycles 1).hom y)) at h
  rw [hGy] at h
  exact mul_ne_zero ha hξ (hι (h.symm.trans (map_zero ι).symm))

/-- **The torsion of a complex of length three with split top differential.**  The torsion over a
field containing `R` is `det P / a` up to a unit of `R`, also when `det P = 0`. -/
theorem exists_unit_acyclicTorsion_extendScalars_eq_det_div_of_leftInverse
    (hι : Function.Injective ι) (hN : ∀ i, 3 < i → N i = 0) (hχ : N 0 + N 2 = N 1 + N 3)
    (a : R) (ha : a ≠ 0) {n : ℕ} (P : Matrix (Fin n) (Fin n) R)
    (h0 : Nonempty (D.homology 0 ≃ₗ[R] R ⧸ Ideal.span {a}))
    (h1 : Nonempty (D.homology 1 ≃ₗ[R] (Fin n → R) ⧸ LinearMap.range P.mulVecLin))
    (L : D.X 2 →ₗ[R] D.X 3) (hL : ∀ x, L ((D.d 3 2).hom x) = x) :
    ∃ u : Rˣ, acyclicTorsion (ExtendScalars.complex ι D)
      (fun i => ExtendScalars.basis ι (c i)) = ι u * ι P.det / ι a := by
  have h0' : ∀ x : D.X 0, ∃ w, (D.d 1 0).hom w = a • x := by
    obtain ⟨e⟩ := h0
    refine exists_d_eq_smul_zero D a fun ξ => e.injective ?_
    obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (e ξ)
    rw [map_smul, map_zero, ← hr, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton.2 (dvd_mul_right a r)
  by_cases hP : P.det = 0
  · refine ⟨1, ?_⟩
    rw [hP, map_zero, mul_zero, zero_div]
    unfold acyclicTorsion
    rw [dif_neg (not_acyclic_of_det_eq_zero ι D c hι a ha P hP h0' h1)]
  · have h1' : ∀ x : D.X 1, (D.d 1 0).hom x = 0 → ∃ w, (D.d 2 1).hom w = P.det • x := by
      obtain ⟨e⟩ := h1
      exact exists_d_eq_smul_succ D 0 P.det fun ξ => e.injective (by
        rw [map_smul, map_zero, det_smul_quotient_eq_zero])
    exact (exists_unit_acyclicTorsion_extendScalars_eq_det_div ι D c 3 hN a
      (fun h => ha (hι (h.trans (map_zero ι).symm))) P
      (fun h => hP (hι (h.trans (map_zero ι).symm))) h0 h1
      (subsingleton_homology_of_leftInverse D c hN hχ P.det hP h1' L hL)).2

end Torsion
