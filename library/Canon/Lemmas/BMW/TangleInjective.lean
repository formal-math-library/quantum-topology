import Canon.Lemmas.BMW.DatumWeights
import Canon.Lemmas.BMW.GenericRingPoints
import Canon.Lemmas.BMW.MinusGeneric
import Canon.Lemmas.BMW.TangleHom

/-!
# The tangle algebra detects the algebra of generators and relations

A braiding datum gives a representation of the Kauffman tangle algebra by state sums.  On the
images of the generators it is the tensor representation of the algebra of Birman and Wenzl.  The
tensor representations of the odd orthogonal series are injective and their parameters separate
the generic ring, so the map of Morton and Wassermann is injective.

## Main results

* `BMW.Datum.exists_tangleRep`: the state sum representation of the Kauffman tangle algebra.
* `BWMAlgebra.toTangle_injective`: over the generic ring the map of Morton and Wassermann is
  injective.
-/

open Diagram Diagram.Sliced TensorProduct

namespace Diagram.Sliced.Weights

variable {R : Type*} [CommRing R] {ι : Type*}

/-- An operator under `k` strands, applied to the rest of a word. -/
theorem under_eq_drop (k : ℕ) (T : (List ι → R) → List ι → R) (f : List ι → R) {u : List ι}
    (hu : k ≤ u.length) : under k T f u = T (fun w => f (u.take k ++ w)) (u.drop k) := by
  induction k generalizing f u with
  | zero => simp [under]
  | succ k ih =>
    cases u with
    | nil => simp at hu
    | cons x u => exact ih _ (by simpa using hu)

/-- The matrix of an operator on two states that stands under `k` strands. -/
theorem under_two_apply [Fintype ι] [DecidableEq ι] {n : ℕ} (k : Fin (n - 1))
    (T : (List ι → R) → List ι → R) (M : ι → ι → ι → ι → R)
    (hT : ∀ g a b u, T g (a :: b :: u) = ∑ p, ∑ r, M a b p r * g (p :: r :: u))
    (x y : Fin n → ι) :
    under k.val T (fun w => if w = List.ofFn y then (1 : R) else 0) (List.ofFn x) =
      if ∀ j : Fin n, j ≠ ⟨k.val, by omega⟩ → j ≠ ⟨k.val + 1, by omega⟩ → x j = y j then
        M (x ⟨k.val, by omega⟩) (x ⟨k.val + 1, by omega⟩)
          (y ⟨k.val, by omega⟩) (y ⟨k.val + 1, by omega⟩)
      else 0 := by
  have := k.isLt
  rw [under_eq_drop _ _ _ (by simp; omega), List.drop_eq_getElem_cons (by simp; omega),
    List.drop_eq_getElem_cons (by simp; omega), hT]
  simp only [List.getElem_ofFn]
  have key : ∀ p r : ι, (List.ofFn x).take k.val ++ p :: r :: (List.ofFn x).drop (k.val + 1 + 1) =
      List.ofFn (Function.update (Function.update x ⟨k.val, by omega⟩ p)
        ⟨k.val + 1, by omega⟩ r) := by
    intro p r
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.getElem_ofFn, Function.update_apply, Fin.ext_iff]
    simp only [List.length_ofFn] at h2
    rcases Nat.lt_or_ge i k.val with hi | hi
    · rw [List.getElem_append_left (by simp; omega)]
      simp [show i ≠ k.val by omega, show i ≠ k.val + 1 by omega]
    · rw [List.getElem_append_right (by simp; omega)]
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hi
      simp only [List.length_take, List.length_ofFn, show min k.val n = k.val by omega,
        Nat.add_sub_cancel_left]
      rcases e with _ | _ | e
      · simp
      · simp
      · simp [List.getElem_drop, Nat.add_comm, Nat.add_left_comm,
          show e + (k.val + 2) ≠ k.val + 1 by omega, show e + (k.val + 2) ≠ k.val by omega]
  simp only [key, List.ofFn_inj, mul_ite, mul_one, mul_zero]
  have hiff : ∀ p r : ι, Function.update (Function.update x ⟨k.val, by omega⟩ p)
      (⟨k.val + 1, by omega⟩ : Fin n) r = y ↔
      p = y ⟨k.val, by omega⟩ ∧ r = y ⟨k.val + 1, by omega⟩ ∧
        ∀ j : Fin n, j ≠ ⟨k.val, by omega⟩ → j ≠ ⟨k.val + 1, by omega⟩ → x j = y j := by
    intro p r
    rw [Function.update_eq_iff]
    simp only [Function.update_apply]
    constructor
    · rintro ⟨hr, h⟩
      refine ⟨?_, hr, fun j h0 h1 => by simpa [h0] using h j h1⟩
      simpa using h ⟨k.val, by omega⟩ (by simp [Fin.ext_iff])
    · rintro ⟨hp, hr, h⟩
      refine ⟨hr, fun j h1 => ?_⟩
      by_cases h0 : j = ⟨k.val, by omega⟩
      · simp [h0, hp]
      · simpa [h0] using h j h0 h1
  simp only [hiff, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]

end Diagram.Sliced.Weights

namespace BMW.Datum

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V] (b : Module.Basis ι F V)
  (d : Datum F F ι)

/-- The state sum of one crossing of the strands `k`, `k + 1` is the matrix of the braiding at
position `k` of the tensor power. -/
theorem mat_crossPos (n : ℕ) (k : Fin (n - 1)) :
    d.weights.mat n [KauffmanTangleAlgebra.place n k .crossPos] =
      LinearMap.toMatrixAlgEquiv (Basis.piTensorProduct fun _ : Fin n => b)
        (d.siteX b n k) := by
  have := k.isLt
  have hL : IsSliced [[Elementary.crossPos]] 2 2 := by
    simp [IsSliced, simpleEnds, Elementary.ends]
  ext x y
  rw [siteX, opX]
  refine Eq.trans ?_ (toMatrix_adjacentSite_op₂ b n k d.matX x y).symm
  show d.weights.wordOp ([[Elementary.crossPos]].map (pad k.val (n - 2 - k.val))) _
    (List.ofFn x) = _
  rw [d.weights.wordOp_map_pad hL _ _ _ (by simp; omega)]
  exact Weights.under_two_apply k _ d.X (fun g a c u => rfl) x y

/-- The state sum of a cup over a cap at the strands `k`, `k + 1` is the matrix of `E` at position
`k` of the tensor power. -/
theorem mat_min_max (n : ℕ) (k : Fin (n - 1)) :
    d.weights.mat n [KauffmanTangleAlgebra.place n k .min, KauffmanTangleAlgebra.place n k .max] =
      LinearMap.toMatrixAlgEquiv (Basis.piTensorProduct fun _ : Fin n => b)
        (d.siteE b n k) := by
  have := k.isLt
  have hL : IsSliced [[Elementary.min], [Elementary.max]] 2 2 := by
    simp [IsSliced, simpleEnds, Elementary.ends]
  ext x y
  rw [siteE, opE]
  refine Eq.trans ?_ (toMatrix_adjacentSite_op₂ b n k d.matE x y).symm
  show d.weights.wordOp
    ([[Elementary.min], [Elementary.max]].map (pad k.val (n - 2 - k.val))) _ (List.ofFn x) = _
  rw [d.weights.wordOp_map_pad hL _ _ _ (by simp; omega)]
  refine Weights.under_two_apply k _ (fun a c p r => d.C a c * d.D p r) (fun g a c u => ?_) x y
  simp only [Weights.wordOp, Weights.rowOp, weights, Finset.mul_sum, mul_assoc]

/-- **The state sum representation.** A ring map `f` with `f λ = a`, `f δ` the loop value and
`f z = q⁻¹ - q` extends to the Kauffman tangle algebra, with `G k` going to the braiding and `E k`
to the cup–cap operator at position `k` of the tensor power. -/
theorem exists_tangleRep {R : Type*} [CommRing R] {lam : Rˣ} {δ z : R} (f : R →+* F)
    (hlam : f lam = d.a) (hδ : f δ = d.loopValue) (hz : f z = d.q⁻¹ - d.q) (n : ℕ) :
    ∃ Φ : KauffmanTangleAlgebra R lam δ z n →+* Matrix (Fin n → ι) (Fin n → ι) F,
      (∀ r, Φ (algebraMap R _ r) = algebraMap F _ (f r)) ∧
      ∀ k, Φ (KauffmanTangleAlgebra.G lam δ z k) =
          LinearMap.toMatrixAlgEquiv (Basis.piTensorProduct fun _ : Fin n => b) (d.siteX b n k) ∧
        Φ (KauffmanTangleAlgebra.E lam δ z k) =
          LinearMap.toMatrixAlgEquiv (Basis.piTensorProduct fun _ : Fin n => b)
            (d.siteE b n k) := by
  let _ : Algebra R (Matrix (Fin n → ι) (Fin n → ι) F) :=
    ((algebraMap F (Matrix (Fin n → ι) (Fin n → ι) F)).comp f).toAlgebra'
      fun r x => Algebra.commutes (f r) x
  have hs : ∀ (r : R) (x : Matrix (Fin n → ι) (Fin n → ι) F), r • x = f r • x := fun r x => by
    rw [Algebra.smul_def, Algebra.smul_def]; rfl
  have hl : f ((lam⁻¹ : Rˣ) : R) = d.a⁻¹ := by
    rw [← hlam]
    exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
  set ψ := MonoidAlgebra.lift R (Matrix (Fin n → ι) (Fin n → ι) F) (StripTangle n)
    (d.weights_isRegular.matHom n)
  have hd : ∀ {w : List (List Elementary)} (h : IsSliced w n n),
      ψ (KauffmanTangleAlgebra.diagram R h) = d.weights.mat n w := fun h =>
    (MonoidAlgebra.lift_of _ _).trans (d.weights_isRegular.matHom_mk _ h)
  have hrel : ∀ ⦃x y⦄, KauffmanTangleAlgebra.Rel R lam δ z n x y → ψ x = ψ y := by
    rintro x y ⟨u, v, l, r, ⟨hp, hm, hE, hI, rfl, rfl⟩ | ⟨hk, hc, rfl, rfl⟩ | ⟨hk, hc, rfl, rfl⟩ |
      ⟨ho, hv, rfl, rfl⟩⟩
    · simp only [map_sub, map_smul, hd, hs, hz]
      have h := d.weights.sum_mat_inContext_eq_zero ![1, -1, -(d.q⁻¹ - d.q), d.q⁻¹ - d.q]
        ![[[.crossPos]], [[.crossNeg]], [[.min], [.max]], [[.id, .id]]] (b := 2) (t := 2)
        (by intro i; fin_cases i <;> simp [IsSliced, simpleEnds, Elementary.ends])
        (fun g w hw => by
          have := d.weights_skein g w hw
          simp [Fin.sum_univ_four]
          linear_combination this)
        u v l r 0 (by simp) hp
      simp [Fin.sum_univ_four] at h
      simp only [KauffmanTangleAlgebra.inContext, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.append_assoc] at h ⊢
      linear_combination (norm := module) h
    · simp only [map_smul, hd, hs, hl]
      have h := d.weights.sum_mat_inContext_eq_zero ![1, -d.a⁻¹]
        ![[[.crossPos], [.min]], [[.min]]] (b := 0) (t := 2)
        (by intro i; fin_cases i <;> simp [IsSliced, simpleEnds, Elementary.ends])
        (fun g w hw => by
          have := d.weights_curl_pos g w hw
          simp [Fin.sum_univ_two]
          linear_combination this)
        u v l r 0 (by simp) hk
      simp [Fin.sum_univ_two] at h
      simp only [KauffmanTangleAlgebra.inContext, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.append_assoc] at h ⊢
      linear_combination (norm := module) h
    · simp only [map_smul, hd, hs, hlam]
      have h := d.weights.sum_mat_inContext_eq_zero ![1, -d.a]
        ![[[.crossNeg], [.min]], [[.min]]] (b := 0) (t := 2)
        (by intro i; fin_cases i <;> simp [IsSliced, simpleEnds, Elementary.ends])
        (fun g w hw => by
          have := d.weights_curl_neg g w hw
          simp [Fin.sum_univ_two]
          linear_combination this)
        u v l r 0 (by simp) hk
      simp [Fin.sum_univ_two] at h
      simp only [KauffmanTangleAlgebra.inContext, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.append_assoc] at h ⊢
      linear_combination (norm := module) h
    · simp only [map_smul, hd, hs, hδ]
      have h := d.weights.sum_mat_inContext_eq_zero ![1, -d.loopValue]
        ![[[.max], [.min]], []] (b := 0) (t := 0)
        (by intro i; fin_cases i <;> simp [IsSliced, simpleEnds, Elementary.ends])
        (fun g w _ => by
          have := d.weights_loop g w
          simp [Fin.sum_univ_two]
          linear_combination this)
        u v l r 0 (by simp) ho
      simp [Fin.sum_univ_two] at h
      simp only [KauffmanTangleAlgebra.inContext, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, List.append_assoc] at h ⊢
      linear_combination (norm := module) h
  let Φ : KauffmanTangleAlgebra R lam δ z n →ₐ[R] Matrix (Fin n → ι) (Fin n → ι) F :=
    RingQuot.liftAlgHom R ⟨ψ, hrel⟩
  have hmk : ∀ {w : List (List Elementary)} (h : IsSliced w n n),
      Φ (KauffmanTangleAlgebra.mk lam δ z (StripTangle.mk w h)) = d.weights.mat n w := fun h =>
    (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (hd h)
  exact ⟨Φ.toRingHom, Φ.commutes, fun k =>
    ⟨(hmk _).trans (d.mat_crossPos b n k), (hmk _).trans (d.mat_min_max b n k)⟩⟩

end BMW.Datum

namespace BWMAlgebra

open BMW (Idx)

/-- Over the generic ring the map of Morton and Wassermann is injective. -/
theorem toTangle_injective (n : ℕ) :
    Function.Injective
      (toTangle GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z n) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  have hmem : x ∈ Submodule.span GenericRing (Set.range (BMWAlgebraB.normalWord
      (gSeq GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z n)
      (gInvSeq GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z n)
      (eSeq GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z n) (n - 1))) := by
    rw [span_normalWord_eq_top]
    exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun GenericRing).1 hmem
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [GenericRing.eq_zero_of_forall_point (c s) n, zero_smul]
  intro q hq m hm f hfl hfz
  have hqC : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hzC : (q : ℂ) ^ 2 - 1 ≠ 0 := by
    have : q ^ 2 - 1 ≠ 0 := by nlinarith
    exact_mod_cast this
  set d := (BMW.Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m with hd
  have hdq : d.q = (q : ℂ) := by
    rw [hd, BMW.Datum.iter_q]
    rfl
  have hda : d.a = (q : ℂ) ^ (2 * m) := by
    rw [hd, BMW.Datum.iter_a]
    exact one_mul _
  rw [← hdq] at hfz
  rw [← hda] at hfl
  have hw : d.q - d.q⁻¹ ≠ 0 := by
    intro h
    apply d.hz
    linear_combination d.q * h + mul_inv_cancel₀ d.hq
  have hfd : f GenericRing.delta = d.loopValue := by
    have h := congrArg f GenericRing.lam_inv_sub_lam
    rw [map_sub, map_mul, map_sub, map_one, hfl, hfz] at h
    have hi : f ((GenericRing.lam⁻¹ : GenericRingˣ) : GenericRing) = d.a⁻¹ := by
      rw [← hfl]
      exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])
    rw [hi] at h
    rw [BMW.Datum.loopValue, ← sub_eq_iff_eq_add', eq_div_iff hw]
    linear_combination h
  let b : Module.Basis (Idx Unit m) ℂ (Idx Unit m → ℂ) := Pi.basisFun ℂ _
  obtain ⟨Φ, hΦ, hΦg⟩ := d.exists_tangleRep b f hfl hfd hfz n
  let a : ℂˣ := Units.mk0 (-(Complex.I * d.a)) (neg_ne_zero.2 (mul_ne_zero Complex.I_ne_zero d.ha))
  let z₀ : ℂˣ := Units.mk0 (Complex.I * (d.q - d.q⁻¹)) (mul_ne_zero Complex.I_ne_zero hw)
  let j : ℂˣ := Units.mk0 (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero)
  have hj : (j : ℂ) * j = -1 := by simp [j]
  have hja : ((j⁻¹ : ℂˣ) : ℂ) = Complex.I := by simp [j, Complex.inv_I]
  obtain ⟨φ, hφ, hφg, hφe⟩ := exists_ringHom_plus (lam := GenericRing.lam)
    (δ := (GenericRing.delta : GenericRing)) (z := GenericRing.z) n f a z₀ j hj
    (Units.ext (by
      rw [Units.val_mul, hja]
      refine hfl.trans ?_
      simp [a, ← mul_assoc]))
    (by rw [hfd, BMW.Datum.delta_kauffman d Complex.I Complex.I_mul_I a z₀ rfl rfl, neg_neg])
    (by
      rw [hfz, Units.val_mul, hja]
      simp [z₀, ← mul_assoc])
  let M := LinearMap.toMatrixAlgEquiv (Basis.piTensorProduct fun _ : Fin n => b)
  let ρ := d.rep b Complex.I Complex.I_mul_I a z₀ rfl rfl n
  have hρ : Function.Injective ρ :=
    BMW.rep_injective_of_real q hq hqC hzC m n hm a z₀ rfl rfl n le_rfl
  have hρg : ∀ i, ρ (BMWAlgebraB.g a z₀ i) = Complex.I • d.siteX b n i :=
    BMW.Datum.rep_g b d Complex.I Complex.I_mul_I a z₀ rfl rfl n
  have hρe : ∀ i, ρ (BMWAlgebraB.e a z₀ i) = (-1 : ℂ) • d.siteE b n i :=
    BMW.Datum.rep_e b d Complex.I Complex.I_mul_I a z₀ rfl rfl n
  have hcomm : ∀ y, M (ρ (φ y)) = Φ (toTangle GenericRing.lam _ GenericRing.z n y) := by
    intro y
    induction y using BWMAlgebra.induction with
    | halg r => simp [hφ, hΦ, AlgHom.commutes, AlgEquiv.commutes]
    | hg i =>
      rw [toTangle_g, (hΦg i).1, hφg, map_smul, hρg, smul_smul]
      simp [j, M]
    | hginv i =>
      rw [g_inv_eq]
      simp only [map_sub, map_one, Algebra.smul_def, map_mul, hφ, hφe, hφg, AlgHom.commutes,
        AlgEquiv.commutes, hΦ, toTangle_g, toTangle_e, (hΦg i).1, (hΦg i).2, map_neg,
        hρg, hρe]
      simp [j, M, ← mul_assoc, ← map_mul]
    | he i =>
      rw [toTangle_e, (hΦg i).2, hφe, map_neg, hρe]
      simp [M]
    | hadd x y hx hy => simp only [map_add, hx, hy]
    | hmul x y hx hy => simp only [map_mul, hx, hy]
  have h0 : φ (∑ i, c i • BMWAlgebraB.normalWord
      (gSeq GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z n)
      (gInvSeq GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z n)
      (eSeq GenericRing.lam (GenericRing.delta : GenericRing) GenericRing.z n) (n - 1) i) = 0 := by
    apply hρ
    apply M.injective
    rw [hcomm, hx, map_zero, map_zero, map_zero]
  choose u hu using exists_map_normalWord n φ hj hφg hφe
  simp only [map_sum, Algebra.smul_def, map_mul, hφ, hu] at h0
  simp only [← Algebra.smul_def, smul_smul] at h0
  have h := Fintype.linearIndependent_iff.1 (BMWAlgebraB.linearIndependent_normalWord a z₀ n)
    _ h0 s
  exact (Units.mul_left_eq_zero (u s)).1 h

end BWMAlgebra
