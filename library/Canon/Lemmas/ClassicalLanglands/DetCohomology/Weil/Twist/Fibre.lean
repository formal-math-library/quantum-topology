import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Twist
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Twist.Content
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Artinian.Module

/-!
# Sections generating a line bundle along a fibre of the coordinate

The functions on the fibre of the coordinate of a chart are free over the base on the elements of
degree zero of its basis of monomials. A section of a line bundle on the chart generates along the
fibre where the determinant of multiplication by the value of a form at it is invertible. For
sections spanning the line bundle along the fibre over the base, these determinants, as polynomials
in the coefficients of a combination, have unit content.

## Main statements

* `DetCohomology.Weil.TripleCover.exists_norm_family`.
-/

open Module Matrix

universe u

namespace DetCohomology.Weil

variable {R P : Type u} [CommRing R] [CommRing P] [Algebra R P]

namespace Chart

variable {u : Pˣ} (C : Chart R u)

/-- The coordinates of a function in degree zero. -/
noncomputable def degreeZero (p : P) (i : Fin C.rank) : R :=
  C.basis.repr p (i, 0)

/-- Multiplication by a function in the basis of the functions on the fibre. -/
noncomputable def fibreMatrix : P →ₗ[R] Matrix (Fin C.rank) (Fin C.rank) R where
  toFun x := Matrix.of fun i j ↦ C.degreeZero (x * C.basis (j, 0)) i
  map_add' x y := by ext i j; simp [degreeZero, add_mul]
  map_smul' c x := by ext i j; simp [degreeZero]

theorem fibreMatrix_apply (x : P) (i j : Fin C.rank) :
    C.fibreMatrix x i j = C.degreeZero (x * C.basis (j, 0)) i :=
  rfl

theorem degreeZero_coe_mul {q : P} (hq : q ∈ C.ring) (i : Fin C.rank) :
    C.degreeZero ((u : P) * q) i = 0 := by
  have h := C.repr_zpow_mul 1 q i (-1)
  rw [neg_add_cancel, zpow_one] at h
  rw [degreeZero, h]
  exact (C.mem_iff q).1 hq i (-1) (by omega)

/-- A function on the chart is the combination of the basis in degree zero with its coordinates
there, up to a multiple of the coordinate. -/
theorem exists_eq_sum_add {p : P} (hp : p ∈ C.ring) :
    ∃ q ∈ C.ring, p = ∑ j, C.degreeZero p j • C.basis (j, 0) + (u : P) * q := by
  set d := p - ∑ j, C.degreeZero p j • C.basis (j, 0) with hd
  have hdmem : d ∈ C.ring := C.ring.sub_mem hp
    (C.ring.sum_mem fun j _ ↦ C.ring.smul_mem (C.basis_mem le_rfl j) _)
  have hd0 : ∀ i, C.basis.repr d (i, 0) = 0 := fun i ↦ by
    simp only [hd, map_sub, map_sum, map_smul, Finsupp.sub_apply, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, Basis.repr_self]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by
      rw [Finsupp.single_eq_of_ne fun h ↦ hj (congrArg Prod.fst h).symm, smul_zero])
      fun hi ↦ absurd (Finset.mem_univ i) hi]
    simp [degreeZero]
  refine ⟨((u⁻¹ : Pˣ) : P) * d, (C.mem_iff _).2 fun i k hk ↦ ?_, ?_⟩
  · have h := C.repr_zpow_mul (-1) d i (k + 1)
    rw [add_neg_cancel_right, zpow_neg_one] at h
    rw [h]
    rcases eq_or_lt_of_le (show k + 1 ≤ 0 by omega) with h0 | h0
    · rw [h0]; exact hd0 i
    · exact (C.mem_iff d).1 hdmem i (k + 1) h0
  · rw [← mul_assoc, Units.mul_inv, one_mul, hd, add_sub_cancel]

/-- In degree zero a product is computed by the matrix of multiplication. -/
theorem degreeZero_mul {x a : P} (hx : x ∈ C.ring) (ha : a ∈ C.ring) :
    C.degreeZero (x * a) = C.fibreMatrix x *ᵥ C.degreeZero a := by
  obtain ⟨q, hq, e⟩ := C.exists_eq_sum_add ha
  ext i
  have h0 := C.degreeZero_coe_mul (C.ring.mul_mem hx hq) i
  rw [mul_left_comm] at h0
  conv_lhs => rw [e, mul_add, Finset.mul_sum]
  simp only [degreeZero, map_add, map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply] at h0 ⊢
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [fibreMatrix_apply, degreeZero, mul_smul_comm, map_smul, Finsupp.smul_apply,
    smul_eq_mul]
  exact mul_comm _ _

/-- If multiplication by the elements of the basis divided by a function is, modulo a prime of the
base, multiplication by a function, the determinant of that function avoids the prime. -/
theorem det_fibreMatrix_notMem {x : P} (hx : x ∈ C.ring) (𝔪 : Ideal R) [𝔪.IsPrime]
    (a : Fin C.rank → P) (ha : ∀ j, a j ∈ C.ring)
    (h : ∀ j i, C.degreeZero (x * a j - C.basis (j, 0)) i ∈ 𝔪) :
    (C.fibreMatrix x).det ∉ 𝔪 := fun hmem ↦ by
  let π := Ideal.Quotient.mk 𝔪
  let A : Matrix (Fin C.rank) (Fin C.rank) R := Matrix.of fun i j ↦ C.degreeZero (a j) i
  have e : (C.fibreMatrix x * A).map π = 1 := by
    ext i j
    have h' := h j i
    rw [show (C.fibreMatrix x * A) = Matrix.of fun i j ↦ C.degreeZero (x * a j) i from by
      ext i j
      rw [Matrix.mul_apply, Matrix.of_apply, C.degreeZero_mul hx (ha j)]
      rfl]
    have h1 : C.degreeZero (C.basis (j, 0)) i = if i = j then 1 else 0 := by
      simp only [degreeZero, Basis.repr_self, Finsupp.single_apply, Prod.mk.injEq, and_true,
        eq_comm (a := j)]
    rw [show C.degreeZero (x * a j - C.basis (j, 0)) i =
      C.degreeZero (x * a j) i - C.degreeZero (C.basis (j, 0)) i by simp [degreeZero], h1] at h'
    rw [Matrix.map_apply, Matrix.of_apply, (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 h',
      Matrix.one_apply]
    split <;> simp
  have := congrArg Matrix.det e
  rw [Matrix.det_one, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_mul, map_mul,
    Ideal.Quotient.eq_zero_iff_mem.2 hmem, zero_mul] at this
  exact zero_ne_one this

end Chart

section Generation

variable {r : ℕ} {E : Setting P r} {T : Triple E} {u : Pˣ} {C : Chart R u}
  {SE : Submodule C.ring E.E.carrier} {SY : Submodule C.ring T.Y.carrier}

theorem TripleCover.form_smul (K : TripleCover T SE SY) (φ : T.Y.carrier →ₗ[P] P)
    (s y : T.Y.carrier) : φ s • y = φ y • s := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun C.ring).1
    (show (1 : C.ring) ∈ Ideal.span (Set.range fun k ↦ K.coverE.f k ^ 2) by
      rw [K.span_pow 2]; trivial)
  have h : ∑ k, (c k : P) * (K.coverE.f k : P) ^ 2 = 1 := by
    simpa using congrArg (Subtype.val : C.ring → P) hc
  have e : ∀ k a b, (K.coverE.f k : P) ^ 2 • φ a • b =
      (K.ψ k a * φ (K.l k) * K.ψ k b) • K.l k := fun k a b ↦ by
    have h₁ : (K.coverE.f k : P) * φ a = K.ψ k a * φ (K.l k) := by
      rw [← smul_eq_mul, ← map_smul, K.smul_eqY, map_smul, smul_eq_mul]
    calc (K.coverE.f k : P) ^ 2 • φ a • b
        = ((K.coverE.f k : P) * φ a) • (K.coverE.f k : P) • b := by
          rw [smul_smul, smul_smul, pow_two]
          congr 1
          ring
      _ = _ := by rw [h₁, K.smul_eqY, smul_smul]
  rw [← one_smul P (φ s • y), ← one_smul P (φ y • s), ← h, Finset.sum_smul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul, mul_smul, e, e]
  congr 2
  ring

/-- The determinant of multiplication by the value of a form at a combination of sections, as a
polynomial in the coefficients. -/
noncomputable def Chart.norm (C : Chart R u) {ι : Type} [Fintype ι] (a : ι → P) :
    MvPolynomial ι R :=
  (∑ i, (MvPolynomial.X i : MvPolynomial ι R) • (C.fibreMatrix (a i)).map MvPolynomial.C).det

theorem Chart.killCompl_norm (C : Chart R u) {ι ι₀ : Type} [Fintype ι] [Fintype ι₀] {e : ι₀ → ι}
    (he : Function.Injective e) (a : ι → P) :
    MvPolynomial.killCompl he (C.norm a) = C.norm fun i ↦ a (e i) := by
  classical
  rw [Chart.norm, Chart.norm, AlgHom.map_det]
  congr 1
  refine Matrix.ext fun i j ↦ ?_
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, map_sum, map_mul, MvPolynomial.killCompl_C]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun l ↦ l ∈ Set.range e),
    show Finset.univ.filter (fun l ↦ l ∈ Set.range e) = Finset.univ.image e by ext l; simp,
    Finset.sum_image he.injOn]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun l ↦ ¬l ∈ Set.range e) fun l hl ↦ by
    rw [MvPolynomial.killCompl, MvPolynomial.aeval_X, dif_neg (Finset.mem_filter.1 hl).2, zero_mul],
    add_zero]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [← MvPolynomial.rename_X (f := e), MvPolynomial.killCompl_rename_app]

theorem Chart.aeval_norm (C : Chart R u) {ι : Type} [Fintype ι] (a : ι → P) {S : Type*}
    [CommRing S] [Algebra R S] (x : ι → S) :
    MvPolynomial.aeval x (C.norm a) =
      (∑ i, x i • (C.fibreMatrix (a i)).map (algebraMap R S)).det := by
  rw [Chart.norm, AlgHom.map_det]
  congr 1
  ext i j
  simp [Matrix.sum_apply]

section BaseChange

variable {S : Type u} [CommRing S] [Algebra R S] {P' : Type u} [CommRing P'] [Algebra S P']
  [Algebra R P'] [IsScalarTower R S P'] {A' : Subalgebra S P'} {φ : P →ₐ[R] P'}

/-- Where the determinant is invertible, one is a multiple of the value up to a multiple of the
coordinate. -/
theorem Chart.exists_one_eq (C : Chart R u) (hA : Spans S φ (C.ring : Set P) (A' : Set P'))
    {ι : Type} [Fintype ι] (a : ι → P) (ha : ∀ i, a i ∈ C.ring) (x : ι → S)
    (hunit : IsUnit (MvPolynomial.aeval x (C.norm a))) :
    ∃ p ∈ A', ∃ q ∈ A', (1 : P') = p * ∑ i, x i • φ (a i) + φ (u : P) * q := by
  rw [C.aeval_norm] at hunit
  set N := ∑ i, x i • (C.fibreMatrix (a i)).map (algebraMap R S) with hN
  let b : Fin C.rank → P' := fun j ↦ φ (C.basis (j, 0))
  let c : Fin C.rank → S := N⁻¹ *ᵥ fun i ↦ algebraMap R S (C.degreeZero 1 i)
  have hmem : ∀ p ∈ C.ring, φ p ∈ A' := hA.mapsTo
  obtain ⟨q₁, hq₁, h₁⟩ := C.exists_eq_sum_add C.ring.one_mem
  choose q hq hprod using fun i j ↦
    C.exists_eq_sum_add (C.ring.mul_mem (ha i) (C.basis_mem (le_refl (0 : ℤ)) j))
  refine ⟨∑ j, c j • b j,
    A'.sum_mem fun j _ ↦ A'.smul_mem (hmem _ (C.basis_mem le_rfl j)) _,
    φ q₁ - ∑ j, c j • ∑ i, x i • φ (q i j),
    A'.sub_mem (hmem _ hq₁) (A'.sum_mem fun j _ ↦ A'.smul_mem
      (A'.sum_mem fun i _ ↦ A'.smul_mem (hmem _ (hq i j)) _) _), ?_⟩
  have hb : ∀ j, (∑ i, x i • φ (a i)) * b j =
      ∑ l, N l j • b l + φ (u : P) * ∑ i, x i • φ (q i j) := fun j ↦ by
    rw [Finset.sum_mul, Finset.mul_sum]
    have : ∀ i, x i • φ (a i) * b j = ∑ l, (x i * algebraMap R S (C.fibreMatrix (a i) l j)) • b l +
        φ (u : P) * (x i • φ (q i j)) := fun i ↦ by
      rw [smul_mul_assoc, ← map_mul, hprod i j, map_add, map_sum, smul_add, Finset.smul_sum,
        map_mul, mul_smul_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, mul_smul, algebraMap_smul]
      rfl
    simp only [this, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_smul, hN, Matrix.sum_apply]
    simp
  have hNc : N *ᵥ c = fun i ↦ algebraMap R S (C.degreeZero 1 i) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  rw [Finset.sum_mul, mul_sub, Finset.mul_sum]
  simp only [smul_mul_assoc, mul_comm (b _), hb, smul_add, Finset.sum_add_distrib, mul_smul_comm]
  rw [add_add_sub_cancel]
  have hsum : ∑ j, c j • ∑ l, N l j • b l = ∑ l, (N *ᵥ c) l • b l := by
    simp only [Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm]
  rw [hsum, hNc, ← map_one φ]
  conv_lhs => rw [h₁]
  rw [map_add, map_sum, map_mul]
  simp [b, algebraMap_smul]

variable {Y' : Obj P'} {SY' : Submodule A' Y'.carrier}

/-- Where the determinant of the value of a form is invertible the combination generates along the
fibre. -/
theorem TripleCover.exists_eq_smul_add (K : TripleCover T SE SY)
    (j : BaseMap S φ T.Y Y') (hA : Spans S φ (C.ring : Set P) (A' : Set P'))
    (hY : Spans S j.toLin (SY : Set T.Y.carrier) (SY' : Set Y'.carrier))
    {ι : Type} [Fintype ι] (v : ι → T.Y.carrier) (hv : ∀ i, v i ∈ SY)
    {ψ : T.Y.carrier →ₗ[P] P} (hψ : ∀ y ∈ SY, ψ y ∈ C.ring) (x : ι → S)
    (hunit : IsUnit (MvPolynomial.aeval x (C.norm fun i ↦ ψ (v i)))) :
    ∀ y ∈ SY', ∃ p ∈ A', ∃ z ∈ SY', y = p • ∑ i, x i • j.toLin (v i) + φ (u : P) • z := by
  obtain ⟨p, hp, q, hq, hone⟩ := C.exists_one_eq hA _ (fun i ↦ hψ _ (hv i)) _ hunit
  set s₀ := ∑ i, x i • j.toLin (v i) with hs₀
  have hkey : ∀ y ∈ SY, j.toLin y =
      (p * φ (ψ y)) • s₀ + φ (u : P) • q • j.toLin y := fun y hy ↦ by
    have h : (∑ i, x i • φ (ψ (v i))) • j.toLin y = φ (ψ y) • s₀ := by
      rw [hs₀, Finset.sum_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_assoc, ← j.map_smul, K.form_smul, j.map_smul, smul_comm]
    conv_lhs => rw [← one_smul P' (j.toLin y), hone]
    rw [add_smul, mul_smul, mul_smul, h, ← mul_smul]
  intro y hy
  have hy' := hY.mem_span y hy
  clear hy
  induction hy' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨y, hy, rfl⟩ := hy
    have hc : p * φ (ψ y) ∈ A' := A'.mul_mem hp (hA.mapsTo _ (hψ y hy))
    exact ⟨_, hc, q • j.toLin y, SY'.smul_mem ⟨q, hq⟩ (hY.mapsTo y hy), hkey y hy⟩
  | zero => exact ⟨0, A'.zero_mem, 0, zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨p₁, hp₁, z₁, hz₁, rfl⟩ := ha
    obtain ⟨p₂, hp₂, z₂, hz₂, rfl⟩ := hb
    exact ⟨p₁ + p₂, A'.add_mem hp₁ hp₂, z₁ + z₂, add_mem hz₁ hz₂,
      by rw [add_smul, smul_add]; abel⟩
  | smul c a _ ha =>
    obtain ⟨p₁, hp₁, z₁, hz₁, rfl⟩ := ha
    exact ⟨c • p₁, A'.smul_mem hp₁ c, c • z₁, (SY'.restrictScalars S).smul_mem c hz₁,
      by rw [smul_add, smul_assoc, smul_comm c (φ (u : P))]⟩

end BaseChange

section Content

/-- The functions that vanish on the fibre over a prime of the base have coordinates in degree zero
in it. -/
theorem Chart.degreeZero_mul_mem (C : Chart R u) (𝔪 : Ideal R) {z : C.ring}
    (hz : z ∈ Ideal.span (insert (⟨u, C.coe_mem⟩ : C.ring) (algebraMap R C.ring '' 𝔪)))
    (c : C.ring) (i : Fin C.rank) : C.degreeZero ((c : P) * z) i ∈ 𝔪 := by
  induction hz using Submodule.span_induction generalizing c with
  | mem z hz =>
    rcases hz with rfl | ⟨m, hm, rfl⟩
    · rw [mul_comm, C.degreeZero_coe_mul c.2]
      exact zero_mem _
    · show C.degreeZero ((c : P) * algebraMap R P m) i ∈ 𝔪
      rw [mul_comm, ← Algebra.smul_def, Chart.degreeZero, map_smul]
      exact 𝔪.mul_mem_right _ hm
  | zero => simp [Chart.degreeZero]
  | add a b _ _ ha hb =>
    simpa [Chart.degreeZero, mul_add] using 𝔪.add_mem (ha c) (hb c)
  | smul d a _ ha =>
    show C.degreeZero ((c : P) * ((d : P) * a)) i ∈ 𝔪
    rw [← mul_assoc]
    exact ha (c * d)

/-- The ideal of the functions on the chart vanishing on the fibre over a prime of the base. -/
noncomputable abbrev Chart.fibreIdeal (C : Chart R u) (𝔪 : Ideal R) : Ideal C.ring :=
  Ideal.span (insert (⟨u, C.coe_mem⟩ : C.ring) (algebraMap R C.ring '' 𝔪))

theorem Chart.finite_quotient_fibreIdeal (C : Chart R u) (𝔪 : Ideal R) :
    Module.Finite R (C.ring ⧸ C.fibreIdeal 𝔪) := by
  classical
  refine ⟨⟨Finset.univ.image fun j ↦
    Ideal.Quotient.mk (C.fibreIdeal 𝔪) ⟨C.basis (j, 0), C.basis_mem le_rfl j⟩, eq_top_iff.2 ?_⟩⟩
  rintro x -
  obtain ⟨⟨p, hp⟩, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨q, hq, e⟩ := C.exists_eq_sum_add hp
  have e' : (⟨p, hp⟩ : C.ring) = ∑ j, C.degreeZero p j •
      (⟨C.basis (j, 0), C.basis_mem le_rfl j⟩ : C.ring) + ⟨u, C.coe_mem⟩ * ⟨q, hq⟩ :=
    Subtype.ext (by simpa using e)
  rw [e', map_add, map_sum, map_mul, Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.subset_span (Set.mem_insert _ _)), zero_mul, add_zero]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  exact Submodule.smul_mem _ (C.degreeZero p j)
    (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

/-- Only finitely many maximal ideals of a chart lie over a maximal ideal of the base and on the
fibre. -/
theorem Chart.finite_maximal (C : Chart R u) (𝔪 : Ideal R) [𝔪.IsMaximal] :
    Finite {M : Ideal C.ring // M.IsMaximal ∧ C.fibreIdeal 𝔪 ≤ M} := by
  let B := C.ring ⧸ C.fibreIdeal 𝔪
  have : Module.Finite R B := C.finite_quotient_fibreIdeal 𝔪
  let := Ideal.Quotient.field 𝔪
  let : Algebra (R ⧸ 𝔪) B := (Ideal.Quotient.lift 𝔪 (algebraMap R B)
    fun m hm ↦ Ideal.Quotient.eq_zero_iff_mem.2
      (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨m, hm, rfl⟩))).toAlgebra
  have : IsScalarTower R (R ⧸ 𝔪) B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite (R ⧸ 𝔪) B := Module.Finite.of_restrictScalars_finite R _ _
  have := IsArtinianRing.of_finite (R ⧸ 𝔪) B
  refine Finite.of_injective (β := MaximalSpectrum B)
    (fun M ↦ ⟨M.1.map (Ideal.Quotient.mk _), ?_⟩) fun M N h ↦ Subtype.ext ?_
  · have := M.2.1
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective M.2.1).resolve_left
      fun h ↦ M.2.1.ne_top ?_
    have h' := congrArg (Ideal.comap (Ideal.Quotient.mk (C.fibreIdeal 𝔪))) h
    rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      Ideal.mk_ker, sup_eq_left.2 M.2.2, Ideal.comap_top] at h'
  · have := congrArg (fun I : MaximalSpectrum B ↦ I.asIdeal.comap (Ideal.Quotient.mk _)) h
    simpa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
      M.2.2, N.2.2] using this

/-- On finitely many maximal ideals of a chart some form takes a value outside all at some
section. -/
theorem TripleCover.exists_form_notMem (K : TripleCover T SE SY) {ι : Type u} [Finite ι]
    (M : ι → Ideal C.ring) (hM : ∀ i, (M i).IsMaximal) (hinj : Function.Injective M) :
    ∃ (ψ : T.Y.carrier →ₗ[P] P) (hψ : ∀ y ∈ SY, ψ y ∈ C.ring) (y : T.Y.carrier) (hy : y ∈ SY),
      ∀ i, (⟨ψ y, hψ y hy⟩ : C.ring) ∉ M i := by
  classical
  cases nonempty_fintype ι
  have hcov : ∀ i, ∃ k, K.coverE.f k ∉ M i := fun i ↦ by
    by_contra! h
    obtain ⟨c, hc⟩ := K.coverE.exists_coeff
    exact (hM i).ne_top ((Ideal.eq_top_iff_one _).2
      (hc ▸ Ideal.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _ (h k)))
  choose k hk using hcov
  have hcop : Pairwise (Function.onFun IsCoprime M) := fun i j hne ↦
    Ideal.isCoprime_iff_sup_eq.2 ((hM i).coprime_of_ne (hM j) fun h ↦ hne (hinj h))
  choose w hw using fun i ↦
    Ideal.exists_forall_sub_mem_ideal hcop fun j ↦ if j = i then (1 : C.ring) else 0
  have hψ : ∀ y ∈ SY, (∑ i, (w i : P) • K.ψ (k i) : T.Y.carrier →ₗ[P] P) y ∈ C.ring := fun y hy ↦ by
    simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply]
    exact C.ring.sum_mem fun i _ ↦ C.ring.mul_mem (w i).2 (K.ψ_mem _ y hy)
  have hy : ∑ i, (w i : P) • K.l (k i) ∈ SY :=
    SY.sum_mem fun i _ ↦ SY.smul_mem (w i) (K.l_mem _)
  refine ⟨_, hψ, _, hy, fun i hmem ↦ hk i ?_⟩
  let a : ι → ι → C.ring := fun j l ↦ ⟨K.ψ (k j) (K.l (k l)), K.ψ_mem _ _ (K.l_mem _)⟩
  have hexp : (⟨_, hψ _ hy⟩ : C.ring) = ∑ j, w j * ∑ l, w l * a j l := by
    refine Subtype.ext ?_
    simp [a, LinearMap.coe_sum, Finset.sum_apply, map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [mul_left_comm]
  rw [hexp] at hmem
  have hq : ∀ j, Ideal.Quotient.mk (M i) (w j) = if i = j then 1 else 0 := fun j ↦ by
    rw [Ideal.Quotient.eq.2 (hw j i)]
    split <;> simp
  have h0 := Ideal.Quotient.eq_zero_iff_mem.2 hmem
  simp only [map_sum, map_mul, hq, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h0
  rw [Ideal.Quotient.eq_zero_iff_mem] at h0
  rwa [show a i i = K.coverE.f (k i) from Subtype.ext (K.ψ_l _)] at h0

/-- Some form at some combination of the sections has determinant outside a given maximal
ideal. -/
theorem TripleCover.exists_coeff_norm_notMem (K : TripleCover T SE SY) {ι₀ : Type} [Fintype ι₀]
    (v : ι₀ → T.Y.carrier) (hv : ∀ i, v i ∈ SY)
    (hgen : ∀ y ∈ SY, ∃ c : ι₀ → R, ∃ z ∈ SY, y = ∑ i, c i • v i + (u : P) • z)
    (𝔪 : Ideal R) [𝔪.IsMaximal] :
    ∃ ψ : T.Y.carrier →ₗ[P] P, (∀ y ∈ SY, ψ y ∈ C.ring) ∧
      ∃ m, MvPolynomial.coeff m (C.norm fun i ↦ ψ (v i)) ∉ 𝔪 := by
  have := C.finite_maximal 𝔪
  obtain ⟨ψ, hψ, y₀, hy₀, hout⟩ := K.exists_form_notMem
    (fun M : {M : Ideal C.ring // M.IsMaximal ∧ C.fibreIdeal 𝔪 ≤ M} ↦ M.1) (fun M ↦ M.2.1)
    Subtype.val_injective
  obtain ⟨c, z, hz, hc⟩ := hgen y₀ hy₀
  have hx : ∑ i, c i • ψ (v i) ∈ C.ring :=
    C.ring.sum_mem fun i _ ↦ C.ring.smul_mem (hψ _ (hv i)) _
  have htop : Ideal.span {(⟨_, hx⟩ : C.ring)} ⊔ C.fibreIdeal 𝔪 = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    refine hout ⟨M, hM, le_sup_right.trans hle⟩ ?_
    have e : (⟨ψ y₀, hψ y₀ hy₀⟩ : C.ring) = ⟨_, hx⟩ + ⟨u, C.coe_mem⟩ * ⟨ψ z, hψ z hz⟩ :=
      Subtype.ext (by simp [hc, LinearMap.map_smul_of_tower])
    rw [e]
    exact M.add_mem (hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
      (M.mul_mem_right _ (hle (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_insert _ _)))))
  obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1
    (show (1 : C.ring) ∈ Ideal.span {(⟨_, hx⟩ : C.ring)} ⊔ C.fibreIdeal 𝔪 from
      htop ▸ Submodule.mem_top)
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hp
  refine ⟨ψ, hψ, ?_⟩
  by_contra! hall
  refine C.det_fibreMatrix_notMem hx 𝔪 (fun j ↦ (a : P) * C.basis (j, 0))
    (fun j ↦ C.ring.mul_mem a.2 (C.basis_mem le_rfl j)) (fun j i ↦ ?_) ?_
  · have := C.degreeZero_mul_mem 𝔪 hq ⟨C.basis (j, 0), C.basis_mem le_rfl j⟩ i
    have e := congrArg (Subtype.val : C.ring → P) hpq
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_one] at e
    have e' : (∑ i, c i • ψ (v i)) * ((a : P) * C.basis (j, 0)) - C.basis (j, 0) =
        -(C.basis (j, 0) * (q : P)) := by
      linear_combination (C.basis (j, 0)) * e
    rw [e', show C.degreeZero (-(C.basis (j, 0) * (q : P))) i =
      -C.degreeZero (C.basis (j, 0) * (q : P)) i by simp [Chart.degreeZero]]
    exact neg_mem this
  · have e' : (C.fibreMatrix (∑ i, c i • ψ (v i))).det =
        MvPolynomial.aeval c (C.norm fun i ↦ ψ (v i)) := by
      rw [C.aeval_norm]
      simp [map_sum]
    rw [e', MvPolynomial.aeval_eq_eval, MvPolynomial.eval_eq]
    exact Ideal.sum_mem _ fun m _ ↦ 𝔪.mul_mem_right _ (hall m)

/-- Finitely many determinants of values of forms, whose parts in the variables of sections spanning
along the fibre have jointly unit content, such that where one is invertible, over any algebra, the
combination of the sections generates along the fibre. -/
theorem TripleCover.exists_norm_family (K : TripleCover T SE SY) {ι ι₀ : Type} [Fintype ι]
    [Fintype ι₀] {e : ι₀ → ι} (he : Function.Injective e) (v : ι → T.Y.carrier)
    (hv : ∀ i, v i ∈ SY)
    (hgen : ∀ y ∈ SY, ∃ c : ι₀ → R, ∃ z ∈ SY, y = ∑ i, c i • v (e i) + (u : P) • z) :
    ∃ (m : ℕ) (g : Fin m → MvPolynomial ι R),
      MvPolynomial.HasUnitContent (fun l ↦ MvPolynomial.killCompl he (g l)) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S] (P' : Type u) [CommRing P'] [Algebra S P']
        [Algebra R P'] [IsScalarTower R S P'] (A' : Subalgebra S P') (φ : P →ₐ[R] P') (Y' : Obj P')
        (SY' : Submodule A' Y'.carrier) (j : BaseMap S φ T.Y Y'),
        Spans S φ (C.ring : Set P) (A' : Set P') →
        Spans S j.toLin (SY : Set T.Y.carrier) (SY' : Set Y'.carrier) →
        ∀ (x : ι → S) (l : Fin m), IsUnit (MvPolynomial.aeval x (g l)) →
          ∀ y ∈ SY', ∃ p ∈ A', ∃ z ∈ SY',
            y = p • ∑ i, x i • j.toLin (v i) + φ (u : P) • z := by
  classical
  let Ψ := {ψ : T.Y.carrier →ₗ[P] P // ∀ y ∈ SY, ψ y ∈ C.ring}
  let g : Ψ → MvPolynomial ι R := fun ψ ↦ C.norm fun i ↦ ψ.1 (v i)
  let G : Ψ × (ι₀ →₀ ℕ) → R := fun mψ ↦ (MvPolynomial.killCompl he (g mψ.1)).coeff mψ.2
  have htop : Ideal.span (Set.range G) = ⊤ := by
    by_contra hne
    obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨ψ, hψ, m, hm⟩ := K.exists_coeff_norm_notMem (fun i ↦ v (e i)) (fun i ↦ hv _) hgen 𝔪
    refine hm (hle (Ideal.subset_span ⟨(⟨ψ, hψ⟩, m), ?_⟩))
    show (MvPolynomial.killCompl he (C.norm fun i ↦ ψ (v i))).coeff m = _
    rw [C.killCompl_norm]
  obtain ⟨s, hs, hone⟩ := Submodule.mem_span_finite_of_mem_span
    (show (1 : R) ∈ Ideal.span _ from htop ▸ Submodule.mem_top)
  choose a ha using fun r : s ↦ hs r.2
  let σ : Fin (Fintype.card s) ≃ s := (Fintype.equivFin s).symm
  refine ⟨_, fun l ↦ g (a (σ l)).1, fun 𝔭 h𝔭 ↦ ?_, ?_⟩
  · by_contra! h
    refine h𝔭.ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.span_le.2 (fun r hr ↦ ?_) hone))
    have := h (σ.symm ⟨r, hr⟩) (a ⟨r, hr⟩).2
    rw [Equiv.apply_symm_apply] at this
    rw [← show G (a ⟨r, hr⟩) = r from ha ⟨r, hr⟩]
    exact this
  · intro S _ _ P' _ _ _ _ A' φ Y' SY' j hA hY x l hl
    exact K.exists_eq_smul_add j hA hY v hv (a (σ l)).1.2 x hl

end Content

end Generation

end DetCohomology.Weil
