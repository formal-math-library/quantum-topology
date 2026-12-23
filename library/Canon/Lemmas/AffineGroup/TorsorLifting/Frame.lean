/-
Frames of affine torsors under linearly reductive groups.
-/
import Canon.Lemmas.AffineGroup.GeneralLinearQuotient
import Canon.Lemmas.AffineGroup.Torsor.BaseChange
import Canon.Lemmas.AffineGroup.TorsorLifting.Average
import Canon.Lemmas.RingTheory.SmoothSource

/-!
# Frames

Let `c` be an `n × n` matrix of coefficients of `G = Spec H`.  A frame of size `N` is a pair of an
`N × n` matrix `a` and an `n × N` matrix `b` with `b a = 1`; `G` acts freely on their scheme by
`(a, b) ↦ (a c, c⁻¹ b)`.  If `G` is linearly reductive this scheme is a torsor over an affine
quotient, which is smooth, and every affine torsor has an equivariant map to one of these schemes,
whether or not the vector bundle that it defines is free.

## Main results

* `HopfAlgebra.FrameRing.isTorsor`, `HopfAlgebra.FrameRing.smooth_invariants`: the quotient.
* `RightComodule.IsAlgebraCoaction.IsTorsor.exists_frame`: every torsor has a frame.
-/

noncomputable section

open TensorProduct Coalgebra MvPolynomial

universe u

/-- The product of two sums of pure tensors. -/
theorem Algebra.TensorProduct.sum_tmul_mul_sum_tmul {R A B ι κ : Type*} [CommSemiring R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] (s : Finset ι) (t : Finset κ)
    (x : ι → A) (y : κ → A) (p : ι → B) (q : κ → B) :
    (∑ i ∈ s, x i ⊗ₜ[R] p i) * (∑ j ∈ t, y j ⊗ₜ[R] q j) =
      ∑ i ∈ s, ∑ j ∈ t, (x i * y j) ⊗ₜ[R] (p i * q j) := by
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Algebra.TensorProduct.tmul_mul_tmul ..

/-- A free action of a linearly reductive group makes an affine scheme a torsor over the spectrum
of the invariants. -/
theorem RightComodule.IsAlgebraCoaction.isTorsor_invariantSubalgebra {k H A : Type*} [Field k]
    [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A] {P : RightComodule k H A}
    (hP : P.IsAlgebraCoaction) {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
    (hfree : Function.Surjective hP.shear) : hP.IsTorsor hP.invariantSubalgebra := by
  refine ⟨fun b ↦ b.2, hP.faithfullyFlat hμ hfree, ?_⟩
  convert hP.bijective_shear hμ hfree using 1
  funext z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact (hP.relShear_tmul _ a b).trans (hP.shear_tmul a b).symm
  | add x y hx hy => simp only [map_add, hx, hy]

namespace HopfAlgebra

variable (k : Type u) [Field k] (N n : ℕ)

/-- The equations `b a = 1` of frames; `(true, r, j)` is `b_{jr}` and `(false, r, j)` is
`a_{rj}`. -/
def frameIdeal : Ideal (MvPolynomial (Bool × Fin N × Fin n) k) :=
  Ideal.span (Set.range fun p : Fin n × Fin n ↦
    (∑ r, X (true, r, p.1) * X (false, r, p.2)) - C (if p.1 = p.2 then (1 : k) else 0))

/-- The coordinate ring of the scheme of frames. -/
abbrev FrameRing : Type u := MvPolynomial (Bool × Fin N × Fin n) k ⧸ frameIdeal k N n

namespace FrameRing

variable {k N n}

/-- The coordinates of the scheme of frames. -/
def coord (p : Bool × Fin N × Fin n) : FrameRing k N n := Ideal.Quotient.mk _ (X p)

/-- The relations between the coordinates. -/
theorem sum_coord_mul (j l : Fin n) :
    ∑ r, coord (k := k) (N := N) (true, r, j) * coord (false, r, l) = if j = l then 1 else 0 := by
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (α := MvPolynomial (Bool × Fin N × Fin n) k)
      (Set.mem_range_self (f := fun p : Fin n × Fin n ↦
        (∑ r, X (true, r, p.1) * X (false, r, p.2)) - C (if p.1 = p.2 then (1 : k) else 0)) (j, l)))
  rw [map_sub, sub_eq_zero, map_sum] at h
  simp only [map_mul] at h
  refine h.trans ?_
  split_ifs <;> simp <;> rfl

variable {Y : Type*} [CommRing Y] [Algebra k Y]

/-- The point of a tuple satisfying the equations. -/
def lift (v : Bool × Fin N × Fin n → Y)
    (hv : ∀ j l, ∑ r, v (true, r, j) * v (false, r, l) = if j = l then 1 else 0) :
    FrameRing k N n →ₐ[k] Y :=
  Ideal.Quotient.liftₐ (frameIdeal k N n) (aeval v) fun x hx ↦ by
    refine (Ideal.span_le.mpr ?_ : frameIdeal k N n ≤ RingHom.ker (aeval v).toRingHom) hx
    rintro _ ⟨⟨j, l⟩, rfl⟩
    simp [hv j l]

/-- The value of a point at a coordinate. -/
@[simp]
theorem lift_coord (v : Bool × Fin N × Fin n → Y)
    (hv : ∀ j l, ∑ r, v (true, r, j) * v (false, r, l) = if j = l then 1 else 0)
    (p : Bool × Fin N × Fin n) : lift v hv (coord (k := k) p) = v p :=
  aeval_X v p

/-- Algebra maps out of the ring of frames that agree on the coordinates agree. -/
theorem algHom_ext {f g : FrameRing k N n →ₐ[k] Y} (h : ∀ p, f (coord p) = g (coord p)) :
    f = g :=
  Ideal.Quotient.algHom_ext k (MvPolynomial.algHom_ext h)

instance : Algebra.FiniteType k (FrameRing k N n) :=
  Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k (frameIdeal k N n))
    Ideal.Quotient.mk_surjective

/-- The scheme of frames is formally smooth. -/
instance formallySmooth : Algebra.FormallySmooth k (FrameRing k N n) := by
  refine Algebra.FormallySmooth.iff_comp_surjective.mpr fun B _ _ I hI f ↦ ?_
  choose v hv using fun p ↦ Ideal.Quotient.mk_surjective (f (coord p))
  let a : Matrix (Fin N) (Fin n) B := Matrix.of fun r l ↦ v (false, r, l)
  let b : Matrix (Fin n) (Fin N) B := Matrix.of fun j r ↦ v (true, r, j)
  let ε : Matrix (Fin n) (Fin n) B := b * a - 1
  have hε : ∀ j l, ε j l ∈ I := fun j l ↦ by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    show Ideal.Quotient.mk I ((b * a) j l - (1 : Matrix (Fin n) (Fin n) B) j l) = 0
    rw [map_sub, Matrix.mul_apply, map_sum, sub_eq_zero]
    calc ∑ r, Ideal.Quotient.mk I (b j r * a r l)
        = ∑ r, f (coord (true, r, j) * coord (false, r, l)) :=
          Finset.sum_congr rfl fun r _ ↦ by rw [map_mul, map_mul]; exact congrArg₂ _ (hv _) (hv _)
      _ = f (if j = l then 1 else 0) := by rw [← map_sum, sum_coord_mul]
      _ = _ := by rw [Matrix.one_apply]; split <;> simp
  have hεε : ε * ε = 0 := by
    ext j l
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have := Ideal.mul_mem_mul (hε j m) (hε m l)
    rwa [← pow_two, hI, Ideal.mem_bot] at this
  let b' : Matrix (Fin n) (Fin N) B := (1 - ε) * b
  have hb' : b' * a = 1 := by
    rw [Matrix.mul_assoc, show b * a = 1 + ε by simp [ε]]
    simp [Matrix.sub_mul, Matrix.mul_add, hεε]
  let w : Bool × Fin N × Fin n → B := fun p ↦ bif p.1 then b' p.2.2 p.2.1 else a p.2.1 p.2.2
  refine ⟨lift w fun j l ↦ ?_, algHom_ext fun p ↦ ?_⟩
  · have := congrFun (congrFun hb' j) l
    simpa [Matrix.mul_apply, w, Matrix.one_apply] using this
  · rw [AlgHom.comp_apply, lift_coord, ← hv]
    obtain ⟨_ | _, r, j⟩ := p
    · rfl
    · refine Ideal.Quotient.eq.mpr ?_
      have h1 : w (true, r, j) - v (true, r, j) = -∑ m, ε j m * b m r := by
        simp [w, b', Matrix.sub_mul, Matrix.mul_apply, b]
      rw [h1]
      exact neg_mem (Ideal.sum_mem _ fun m _ ↦ Ideal.mul_mem_right _ _ (hε j m))

instance : Algebra.FinitePresentation k (FrameRing k N n) :=
  Algebra.FinitePresentation.of_finiteType.mp inferInstance

instance : Algebra.Smooth k (FrameRing k N n) := ⟨inferInstance, inferInstance⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {c : Fin n → Fin n → H}
  (hc : FDComod.IsComatrix (k := k) c)

/-- The action `(a, b) ↦ (a c, c⁻¹ b)` on functions. -/
def translate : FrameRing k N n →ₐ[k] FrameRing k N n ⊗[k] H :=
  lift (k := k) (N := N) (Y := FrameRing k N n ⊗[k] H)
    (fun p ↦ ∑ l, coord (k := k) (N := N) (p.1, p.2.1, l) ⊗ₜ[k]
      bif p.1 then HopfAlgebra.antipode k (c p.2.2 l) else c l p.2.2)
    fun j i ↦ by
      refine (Finset.sum_congr rfl fun r _ ↦
        Algebra.TensorProduct.sum_tmul_mul_sum_tmul ..).trans ?_
      simp only [cond_true, cond_false]
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm).trans ?_
      simp only [← sum_tmul, sum_coord_mul, ite_tmul, Finset.sum_ite_eq, Finset.mem_univ,
        if_true, ← tmul_sum, hc.sum_antipode_mul]
      split <;> simp [Algebra.TensorProduct.one_def]

/-- The action on a coordinate. -/
theorem translate_coord (e : Bool) (r : Fin N) (j : Fin n) :
    translate hc (coord (e, r, j)) =
      ∑ l, coord (e, r, l) ⊗ₜ bif e then HopfAlgebra.antipode k (c j l) else c l j :=
  lift_coord ..

/-- The comodule of frames. -/
def coaction : RightComodule k H (FrameRing k N n) :=
  RightComodule.ofAlgHom (translate hc)
    (by
      have key : (Algebra.TensorProduct.assoc k k k (FrameRing k N n) H H).toAlgHom.comp
          ((Algebra.TensorProduct.map (translate hc) (AlgHom.id k H)).comp (translate hc)) =
          (Algebra.TensorProduct.map (AlgHom.id k (FrameRing k N n))
            (Bialgebra.comulAlgHom k H)).comp (translate hc) := by
        refine algHom_ext (k := k) (N := N) (n := n) (Y := FrameRing k N n ⊗[k] (H ⊗[k] H))
          fun p ↦ ?_
        obtain ⟨e, r, j⟩ := p
        cases e
        · simp [translate_coord, hc.1, sum_tmul, tmul_sum]
          exact Finset.sum_comm
        · have hΔ : ∀ j l, comul (R := k) (HopfAlgebra.antipode k (c j l)) =
              ∑ m, HopfAlgebra.antipode k (c m l) ⊗ₜ[k] HopfAlgebra.antipode k (c j m) :=
            fun j l ↦ Hopf.comul_antipode_eq_sum _ _ _ (hc.1 j l)
          simp [translate_coord, hΔ, sum_tmul, tmul_sum]
          exact Finset.sum_comm
      exact LinearMap.ext fun a ↦ DFunLike.congr_fun key a)
    (by
      have key : (Algebra.TensorProduct.rid k k (FrameRing k N n)).toAlgHom.comp
          ((Algebra.TensorProduct.map (AlgHom.id k (FrameRing k N n))
            (Bialgebra.counitAlgHom k H)).comp (translate hc)) = AlgHom.id k _ := by
        refine algHom_ext (k := k) (N := N) (n := n) fun p ↦ ?_
        obtain ⟨e, r, j⟩ := p
        cases e <;> simp [translate_coord, hc.2]
      exact LinearMap.ext fun a ↦ DFunLike.congr_fun key a)

/-- The comodule of frames is a comodule algebra. -/
theorem isAlgebraCoaction : (coaction (N := N) hc).IsAlgebraCoaction :=
  RightComodule.isAlgebraCoaction_ofAlgHom _ _

/-- The coaction on a coordinate. -/
theorem coaction_coord (e : Bool) (r : Fin N) (j : Fin n) :
    (coaction hc).coact (coord (e, r, j)) =
      ∑ l, coord (e, r, l) ⊗ₜ bif e then HopfAlgebra.antipode k (c j l) else c l j :=
  translate_coord hc e r j

/-- The action on frames is free. -/
theorem surjective_shear
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤) :
    Function.Surjective (isAlgebraCoaction (N := N) hc).shear := by
  refine (isAlgebraCoaction hc).surjective_shear_of_adjoin htop ?_
  rintro _ ⟨⟨j, i⟩, rfl⟩
  refine ⟨∑ r, coord (true, r, j) ⊗ₜ coord (false, r, i), ?_⟩
  simp only [map_sum, RightComodule.IsAlgebraCoaction.shear_tmul, coaction_coord, Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, cond_false]
  rw [Finset.sum_comm]
  simp only [← sum_tmul, sum_coord_mul, ite_tmul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

variable {μ : H →ₗ[k] k} (hμ : RightComodule.IsNormalizedIntegral μ)
  (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ c p.1 p.2) = ⊤)

include hμ htop in
/-- The scheme of frames is a torsor over the spectrum of its invariants. -/
theorem isTorsor :
    (isAlgebraCoaction (N := N) hc).IsTorsor (isAlgebraCoaction (N := N) hc).invariantSubalgebra :=
  (isAlgebraCoaction hc).isTorsor_invariantSubalgebra hμ (surjective_shear hc htop)

include hμ htop in
/-- The quotient of the scheme of frames is smooth. -/
theorem smooth_invariants [Algebra.Smooth k H] :
    Algebra.Smooth k (isAlgebraCoaction (N := N) hc).invariantSubalgebra := by
  have : Algebra.FiniteType k (isAlgebraCoaction (N := N) hc).invariantSubalgebra :=
    (Subalgebra.fg_iff_finiteType _).1 (RightComodule.fg_invariantSubalgebra _ hμ)
  have : Algebra.FinitePresentation k (isAlgebraCoaction (N := N) hc).invariantSubalgebra :=
    Algebra.FinitePresentation.of_finiteType.1 this
  have ht := isTorsor (N := N) hc hμ htop
  have := ht.smooth
  have := ht.faithfullyFlat
  exact Algebra.Smooth.of_faithfullyFlat_source k _ (FrameRing k N n)

end FrameRing

end HopfAlgebra

namespace RightComodule.IsAlgebraCoaction.IsTorsor

open HopfAlgebra

variable {k H R A : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing R] [Algebra k R] [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]
  {P : RightComodule k H A} {hP : P.IsAlgebraCoaction}

/-- Every torsor under a linearly reductive group maps equivariantly to a scheme of frames. -/
theorem exists_frame (h : hP.IsTorsor R) {μ : H →ₗ[k] k} (hμ : IsNormalizedIntegral μ) {n : ℕ}
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) :
    ∃ (N : ℕ) (θ : FrameRing k N n →ₐ[k] A),
      (FrameRing.coaction hc).IsEquivariant P θ.toLinearMap := by
  classical
  let W : Submodule k H :=
    Submodule.span k (Set.range fun p : Fin n × Fin n ↦ HopfAlgebra.antipode k (c p.1 p.2))
  have : Module.Finite k W := Module.Finite.span_of_finite k (Set.finite_range _)
  obtain ⟨u, hu⟩ := hμ.exists_counit_eq W
  obtain ⟨L, hL⟩ := TensorProduct.exists_finset (h.shearInv (1 ⊗ₜ u))
  have hz : (1 : A) ⊗ₜ[k] u = ∑ l ∈ L, (l.1 ⊗ₜ[k] (1 : H)) * P.coact l.2 := by
    rw [← h.relShear_shearInv (1 ⊗ₜ u), hL, map_sum]
    simp only [relShear_tmul]
  let ι := L × Fin n
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let a : ι → Fin n → A := fun r j ↦
    P.twistedReynolds μ (HopfAlgebra.antipode k (c r.2 j)) r.1.1.2
  let b₀ : ι → Fin n → A := fun r j ↦ if r.2 = j then r.1.1.1 else 0
  let b : ι → Fin n → A := fun r m ↦ ∑ l, P.twistedReynolds μ (c m l) (b₀ r l)
  have ha : ∀ r j, P.coact (a r j) = ∑ l, a r l ⊗ₜ c l j := fun r j ↦ by
    rw [P.coact_twistedReynolds hμ (Hopf.comul_antipode_eq_sum _ _ _ (hc.1 r.2 j))]
    simp [a, antipode_antipode_of_commRing]
  have hb : ∀ r m, P.coact (b r m) = ∑ s, b r s ⊗ₜ HopfAlgebra.antipode k (c m s) := fun r m ↦ by
    simp only [b, map_sum, sum_tmul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ P.coact_twistedReynolds hμ (hc.1 m l) _
  let T : A ⊗[k] H →ₗ[k] A := (TensorProduct.rid k A).toLinearMap ∘ₗ μ.lTensor A
  have hT : ∀ (x : A) (z : A ⊗[k] H), T ((x ⊗ₜ 1) * z) = x * T z := fun x z ↦ by
    induction z with
    | zero => simp
    | tmul y g => simp [T]
    | add z z' hz hz' => simp only [mul_add, map_add, hz, hz']
  have hTu : ∀ (g : H) (z : A ⊗[k] H),
      TensorProduct.rid k A ((μ ∘ₗ LinearMap.mulRight k g).lTensor A z) = T (z * (1 ⊗ₜ g)) :=
    fun g z ↦ by
      induction z with
      | zero => simp
      | tmul y g' => simp [T]
      | add z z' hz hz' => simp only [add_mul, map_add, hz, hz']
  have hunit : ∀ l i, ∑ r, b₀ r l * a r i = if l = i then 1 else 0 := by
    intro l i
    rw [Fintype.sum_prod_type]
    simp only [b₀, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [a, twistedReynolds_apply, hTu, ← hT, ← map_sum, ← mul_assoc, ← Finset.sum_mul]
    rw [Finset.sum_coe_sort L (fun x ↦ (x.1 ⊗ₜ[k] (1 : H)) * P.coact x.2), ← hz]
    have : T ((1 : A) ⊗ₜ[k] u * (1 ⊗ₜ HopfAlgebra.antipode k (c l i))) =
        μ (HopfAlgebra.antipode k (c l i) * u) • (1 : A) := by
      simp [T, mul_comm u]
    rw [this, hu _ (Submodule.subset_span ⟨(l, i), rfl⟩), HopfAlgebra.counit_antipode, hc.2,
      ite_smul, one_smul, zero_smul]
  have hba : ∀ m j, ∑ r, b r m * a r j = if m = j then 1 else 0 := by
    intro m j
    have hinv : ∀ r, a r j ⊗ₜ[k] (1 : H) =
        ∑ i, P.coact (a r i) * (1 ⊗ₜ HopfAlgebra.antipode k (c i j)) := fun r ↦ by
      simp only [ha, Finset.sum_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      rw [Finset.sum_comm]
      simp only [← tmul_sum, hc.sum_mul_antipode, tmul_ite, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
    calc ∑ r, b r m * a r j
        = ∑ r, ∑ l, T ((a r j ⊗ₜ 1) * (P.coact (b₀ r l) * (1 ⊗ₜ c m l))) := by
          simp only [b, twistedReynolds_apply, hTu, hT, mul_comm, Finset.mul_sum]
      _ = ∑ l, ∑ i, T (P.coact (∑ r, b₀ r l * a r i) *
            (1 ⊗ₜ (HopfAlgebra.antipode k (c i j) * c m l))) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [hinv, map_sum, Finset.sum_mul, hP.coact_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          rw [show (1 : A) ⊗ₜ[k] (HopfAlgebra.antipode k (c i j) * c m l) =
            (1 ⊗ₜ HopfAlgebra.antipode k (c i j)) * (1 ⊗ₜ c m l) by simp]
          congr 1
          ring
      _ = ∑ l, μ (c m l * HopfAlgebra.antipode k (c l j)) • (1 : A) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [hunit, apply_ite P.coact, hP.coact_one, map_zero, ite_mul, one_mul,
            zero_mul, apply_ite T, Finset.sum_ite_eq, Finset.mem_univ, if_true]
          simp [T, mul_comm]
      _ = if m = j then 1 else 0 := by
          rw [← Finset.sum_smul, ← map_sum, hc.sum_mul_antipode]
          split <;> simp [hμ.map_one]
  refine ⟨Fintype.card ι,
    FrameRing.lift (fun p ↦ bif p.1 then b (e.symm p.2.1) p.2.2 else a (e.symm p.2.1) p.2.2)
      (fun j l ↦ ?_), ?_⟩
  · simp only [cond_true, cond_false]
    rw [Equiv.sum_comp e.symm (fun r ↦ b r j * a r l)]
    exact hba j l
  · set θ := FrameRing.lift (k := k)
      (fun p : Bool × Fin (Fintype.card ι) × Fin n ↦
        bif p.1 then b (e.symm p.2.1) p.2.2 else a (e.symm p.2.1) p.2.2) _
    have key : (Algebra.TensorProduct.map θ (AlgHom.id k H)).comp (FrameRing.translate hc) =
        hP.algHom.comp θ := by
      refine FrameRing.algHom_ext fun ⟨s, r, j⟩ ↦ ?_
      cases s <;> simp [θ, FrameRing.translate_coord, ha, hb]
    exact LinearMap.ext fun x ↦ DFunLike.congr_fun key x

end RightComodule.IsAlgebraCoaction.IsTorsor
