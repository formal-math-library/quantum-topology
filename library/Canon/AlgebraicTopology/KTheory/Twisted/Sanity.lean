import Canon.AlgebraicTopology.CechCohomology.Exponential.Sanity
import Canon.AlgebraicTopology.KTheory.Twisted

universe u

namespace KTheory

/-- The relation set of `K0 R`. -/
private abbrev rel (R : Type u) [Ring R] : Set (FreeAbelianGroup (FGProj R)) :=
  {x | ∃ L M N : FGProj R, Nonempty (L.1 ≃ₗ[R] M.1 × N.1) ∧ x = .of L - .of M - .of N}

/-- Additivity: if `L ≅ M ⊕ N` then `[L] = [M] + [N]` in `K₀ R`. -/
theorem K0.cls_eq_add {R : Type u} [Ring R] (L M N : FGProj R) (e : L.1 ≃ₗ[R] M.1 × N.1) :
    K0.cls L = K0.cls M + K0.cls N := by
  have h : (QuotientAddGroup.mk (FreeAbelianGroup.of L - .of M - .of N) : K0 R) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨L, M, N, ⟨e⟩, rfl⟩)
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub, sub_sub, sub_eq_zero] at h
  exact h

/-- The class of the zero module is zero. -/
theorem K0.cls_eq_zero {R : Type u} [Ring R] (Z : FGProj R) [Subsingleton Z.1] :
    K0.cls Z = 0 := by
  have h := K0.cls_eq_add Z Z Z (LinearEquiv.ofSubsingleton _ _)
  simpa using h

/-- Over a field `K`, the class of the free module `K` is nonzero (its rank is `1`). -/
theorem K0.cls_self_ne_zero (K : Type u) [Field K] :
    K0.cls (⟨ModuleCat.of K K, inferInstance, inferInstance⟩ : FGProj K) ≠ 0 := by
  let r : FreeAbelianGroup (FGProj K) →+ ℤ :=
    FreeAbelianGroup.lift (fun M ↦ (Module.finrank K M.1 : ℤ))
  have hr : AddSubgroup.closure (rel K) ≤ r.ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨L, M, N, ⟨e⟩, rfl⟩
    have := M.2.1
    have := N.2.1
    simp [r, e.finrank_eq, Module.finrank_prod]
  intro h
  have := congrArg (QuotientAddGroup.lift _ r hr) h
  simp [K0.cls, r] at this

end KTheory

section DixmierDouady

variable {X ι : Type u} [TopologicalSpace X] {U : ι → Set X} {n : ℕ} [NeZero n]

private theorem smul_cancel {a b : ℂ} (M : GL (Fin n) ℂ)
    (h : a • (M : Matrix (Fin n) (Fin n) ℂ) = b • (M : Matrix (Fin n) (Fin n) ℂ)) : a = b := by
  have h1 := congrArg (· * ((M⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) h
  simp only [smul_mul_assoc, Units.mul_inv] at h1
  simpa using congrFun (congrFun h1 0) 0

/-- In rank `n ≥ 1` the Dixmier–Douady cocycle is determined by the lifts `g_{ij}`. -/
theorem ProjectiveBundleCocycle.cocycle_unique (P Q : ProjectiveBundleCocycle X ι U n)
    (hg : P.g = Q.g) (i j k : ι) (x : X) (hx : x ∈ U i ∩ U j ∩ U k) :
    P.cocycle.1 i j k x = Q.cocycle.1 i j k x := by
  have h1 := P.g_mul_g i j k x hx
  have h2 := Q.g_mul_g i j k x hx
  rw [hg] at h1
  exact Units.ext (smul_cancel (Q.g i k x) (h1.symm.trans h2))

/-- The obstruction is the class of the scalars, whatever members of the cover are chosen at the
points. -/
theorem ProjectiveBundleCocycle.exists_obstruction_eq (P : ProjectiveBundleCocycle X ι U n)
    {r : X → ι}
    (hr : ∀ x, x ∈ U (r x)) :
    ∃ h, P.obstruction = QuotientAddGroup.mk ⟨fun s => P.scalar (r ∘ s), h⟩ :=
  have h := CechCohomology.exists_mk_comp_eq P.isOpen P.continuousAt_scalar P.coboundary_scalar hr
    fun x => (P.exists_mem x).choose_spec
  ⟨h.choose, h.choose_spec.choose_spec⟩

omit [TopologicalSpace X] in
theorem ProjectiveBundleCocycle.coboundary_three {A : Type*} [AddCommGroup A]
    (b : (Fin 2 → X) → X → A)
    (s : Fin 3 → X) (x : X) : CechCohomology.coboundary b s x =
      b ![s 1, s 2] x - b ![s 0, s 2] x + b ![s 0, s 1] x := by
  rw [CechCohomology.coboundary_apply_apply, CechCohomology.coboundary_apply, Fin.sum_univ_three]
  have h (i : Fin 3) (y z : X) (hy : s (i.succAbove 0) = y) (hz : s (i.succAbove 1) = z) :
      i.removeNth s = ![y, z] := by
    funext j
    fin_cases j
    · exact hy
    · exact hz
  rw [h 0 (s 1) (s 2) rfl rfl, h 1 (s 0) (s 2) rfl rfl, h 2 (s 0) (s 1) rfl rfl]
  simp [sub_eq_add_neg]

/-- `P` is the projective bundle of a vector bundle: on a refinement `V` of the cover the lifts can
be multiplied by functions `b` such that they form a cocycle. -/
def ProjectiveBundleCocycle.IsOfVectorBundle (P : ProjectiveBundleCocycle X ι U n) : Prop :=
  ∃ (r : X → ι) (V : (x : X) → TopologicalSpace.OpenNhdsOf x) (b : X → X → X → ℂˣ),
    (∀ x, (V x : Set X) ⊆ U (r x)) ∧ (∀ x y, ContinuousOn (b x y) (V x ∩ V y)) ∧
      ∀ x y z, ∀ p ∈ (V x ∩ V y ∩ V z : Set X),
        ((b x y p : ℂ) • (P.g (r x) (r y) p).1) * ((b y z p : ℂ) • (P.g (r y) (r z) p).1) =
          (b x z p : ℂ) • (P.g (r x) (r z) p).1

open CechCohomology TopologicalSpace in
theorem ProjectiveBundleCocycle.obstruction_eq_zero_iff (P : ProjectiveBundleCocycle X ι U n) :
    P.obstruction = 0 ↔ P.IsOfVectorBundle := by
  have key (i j k : ι) (p : X) (hp : p ∈ U i ∩ U j ∩ U k) (a b c : ℂˣ) :
      ((a : ℂ) • (P.g i j p).1) * ((b : ℂ) • (P.g j k p).1) = (c : ℂ) • (P.g i k p).1 ↔
        a * b * P.cocycle.1 i j k p = c := by
    rw [smul_mul_smul_comm, P.g_mul_g i j k p hp, smul_smul]
    refine ⟨fun h => Units.ext (smul_cancel _ h), fun h => ?_⟩
    rw [← h]
    rfl
  constructor
  · intro h
    choose r hr using P.exists_mem
    obtain ⟨h', e⟩ := P.exists_obstruction_eq hr
    obtain ⟨β, -, hβ, hc⟩ := (QuotientAddGroup.eq_zero_iff _).1 (e.symm.trans h)
    obtain ⟨V₁, hV₁⟩ := eventually_overlaps.1 hβ
    obtain ⟨V₂, hV₂⟩ := eventually_overlaps.1 hc
    refine ⟨r, fun x => ⟨⟨U (r x), P.isOpen _⟩, hr x⟩ ⊓ (V₁ x ⊓ V₂ x),
      fun x y p => (β ![x, y] p).toMul⁻¹, fun x p hp => hp.1, fun x y p hp => ?_,
      fun x y z p hp => ?_⟩
    · exact ((continuous_toMul.continuousAt.comp (hV₁ ![x, y] p
        (Fin.forall_fin_two.2 ⟨hp.1.2.1, hp.2.2.1⟩))).inv).continuousWithinAt
    · rw [key _ _ _ _ ⟨⟨hp.1.1.1, hp.1.2.1⟩, hp.2.1⟩]
      have h₂ := hV₂ ![x, y, z] p (Fin.forall_fin_succ.2 ⟨hp.1.1.2.2, Fin.forall_fin_two.2
        ⟨hp.1.2.2.2, hp.2.2.2⟩⟩)
      rw [coboundary_three] at h₂
      have h₃ : P.scalar ![r x, r y, r z] p = β ![y, z] p - β ![x, z] p + β ![x, y] p :=
        Eq.trans (congrArg (P.scalar · p) (by funext i; fin_cases i <;> rfl)) h₂
      refine Additive.ofMul.injective ?_
      change -β ![x, y] p + -β ![y, z] p + P.scalar ![r x, r y, r z] p = -β ![x, z] p
      rw [h₃]
      abel
  · rintro ⟨r, V, b, hV, hb, h⟩
    obtain ⟨h', e⟩ := P.exists_obstruction_eq fun x => hV x (V x).mem
    rw [e, QuotientAddGroup.eq_zero_iff]
    refine ⟨fun s p => .ofMul (b (s 0) (s 1) p)⁻¹, fun h => absurd h two_ne_zero,
      eventually_overlaps.2 ⟨V, fun s p hp => ?_⟩, eventually_overlaps.2 ⟨V, fun s p hp => ?_⟩⟩
    · exact (continuous_ofMul.continuousAt.comp ((hb (s 0) (s 1)).continuousAt
        (((V _).isOpen.inter (V _).isOpen).mem_nhds ⟨hp 0, hp 1⟩)).inv)
    · have h₁ := congrArg Additive.ofMul
        ((key _ _ _ p ⟨⟨hV _ (hp 0), hV _ (hp 1)⟩, hV _ (hp 2)⟩ _ _ _).1
        (h (s 0) (s 1) (s 2) p ⟨⟨hp 0, hp 1⟩, hp 2⟩))
      rw [coboundary_three]
      change P.scalar (r ∘ s) p = -Additive.ofMul (b (s 1) (s 2) p) -
        -Additive.ofMul (b (s 0) (s 2) p) +
        -Additive.ofMul (b (s 0) (s 1) p)
      rw [← h₁]
      change P.scalar (r ∘ s) p = -Additive.ofMul (b (s 1) (s 2) p) -
        -(Additive.ofMul (b (s 0) (s 1) p) + Additive.ofMul (b (s 1) (s 2) p) +
          P.scalar (r ∘ s) p) +
        -Additive.ofMul (b (s 0) (s 1) p)
      abel

/-- The Dixmier–Douady class vanishes exactly if `P` is the projective bundle of a vector bundle. -/
theorem ProjectiveBundleCocycle.ddClass_eq_zero_iff [T2Space X] [ParacompactSpace X]
    (P : ProjectiveBundleCocycle X ι U n) : P.ddClass = 0 ↔ P.IsOfVectorBundle := by
  rw [← P.obstruction_eq_zero_iff, ddClass]
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  exact (injective_iff_map_eq_zero _).1 (CechCohomology.bijective_expConnecting (n := 1)).1 _ h

open CechCohomology TopologicalSpace in
theorem ProjectiveBundleCocycle.nsmul_obstruction (P : ProjectiveBundleCocycle X ι U n) :
    n • P.obstruction = 0 := by
  choose r hr using P.exists_mem
  obtain ⟨h, e⟩ := P.exists_obstruction_eq hr
  rw [e, ← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
  let V (x : X) : OpenNhdsOf x := ⟨⟨U (r x), P.isOpen _⟩, hr x⟩
  refine ⟨fun s p => .ofMul (Matrix.GeneralLinearGroup.det (P.g (r (s 0)) (r (s 1)) p)),
    fun h => absurd h two_ne_zero, eventually_overlaps.2 ⟨V, fun s p hp => ?_⟩,
    eventually_overlaps.2 ⟨V, fun s p hp => ?_⟩⟩
  · refine continuous_ofMul.continuousAt.comp
      (Units.isEmbedding_val₀.isInducing.continuousAt_iff.2 ?_)
    exact (Continuous.matrix_det continuous_id).continuousAt.comp
      ((P.continuousOn_g _ _).continuousAt
      (((P.isOpen _).inter (P.isOpen _)).mem_nhds ⟨hp 0, hp 1⟩))
  · have h₁ := congrArg Matrix.det
      (P.g_mul_g (r (s 0)) (r (s 1)) (r (s 2)) p ⟨⟨hp 0, hp 1⟩, hp 2⟩)
    rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin] at h₁
    have h₂ : Matrix.GeneralLinearGroup.det (P.g (r (s 0)) (r (s 1)) p) *
        Matrix.GeneralLinearGroup.det (P.g (r (s 1)) (r (s 2)) p) =
        P.cocycle.1 (r (s 0)) (r (s 1)) (r (s 2)) p ^ n *
          Matrix.GeneralLinearGroup.det (P.g (r (s 0)) (r (s 2)) p) := Units.ext (by simpa using h₁)
    rw [coboundary_three]
    have h₃ := congrArg Additive.ofMul h₂
    rw [ofMul_mul, ofMul_mul, ofMul_pow] at h₃
    refine (eq_sub_of_add_eq h₃.symm).trans ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    abel

/-- The Dixmier–Douady class of a projective bundle with fibres of dimension `n - 1` is `n`-torsion.
-/
theorem ProjectiveBundleCocycle.nsmul_ddClass [T2Space X] [ParacompactSpace X]
    (P : ProjectiveBundleCocycle X ι U n) : n • P.ddClass = 0 := by
  rw [ddClass, ← map_nsmul, P.nsmul_obstruction, map_zero]

open CechCohomology TopologicalSpace in
theorem ProjectiveBundleCocycle.obstruction_eq_of_rescale (P Q : ProjectiveBundleCocycle X ι U n)
    (b : ι → ι → X → ℂˣ) (hb : ∀ i j, ContinuousOn (b i j) (U i ∩ U j))
    (hQ : ∀ i j, ∀ x ∈ U i ∩ U j, (Q.g i j x : Matrix (Fin n) (Fin n) ℂ) =
      (b i j x : ℂ) • (P.g i j x : Matrix (Fin n) (Fin n) ℂ)) :
    Q.obstruction = P.obstruction := by
  choose r hr using P.exists_mem
  obtain ⟨h, e⟩ := P.exists_obstruction_eq hr
  obtain ⟨h', e'⟩ := Q.exists_obstruction_eq hr
  rw [e, e', QuotientAddGroup.eq_iff_sub_mem]
  let V (x : X) : OpenNhdsOf x := ⟨⟨U (r x), P.isOpen _⟩, hr x⟩
  refine ⟨fun s p => .ofMul (b (r (s 0)) (r (s 1)) p), fun h => absurd h two_ne_zero,
    eventually_overlaps.2 ⟨V, fun s p hp => continuous_ofMul.continuousAt.comp
      ((hb _ _).continuousAt (((P.isOpen _).inter (P.isOpen _)).mem_nhds ⟨hp 0, hp 1⟩))⟩,
    eventually_overlaps.2 ⟨V, fun s p hp => ?_⟩⟩
  have key (i j k : ι) (hi : p ∈ U i) (hj : p ∈ U j) (hk : p ∈ U k) :
      b i j p * b j k p * P.cocycle.1 i j k p = Q.cocycle.1 i j k p * b i k p := by
    have h₁ := Q.g_mul_g i j k p ⟨⟨hi, hj⟩, hk⟩
    rw [hQ i j p ⟨hi, hj⟩, hQ j k p ⟨hj, hk⟩, hQ i k p ⟨hi, hk⟩, smul_mul_smul_comm,
      P.g_mul_g i j k p ⟨⟨hi, hj⟩, hk⟩, smul_smul, smul_smul] at h₁
    exact Units.ext (smul_cancel _ h₁)
  have h₂ := congrArg Additive.ofMul (key (r (s 0)) (r (s 1)) (r (s 2)) (hp 0) (hp 1) (hp 2))
  rw [ofMul_mul, ofMul_mul, ofMul_mul] at h₂
  rw [coboundary_three]
  change Additive.ofMul (Q.cocycle.1 (r (s 0)) (r (s 1)) (r (s 2)) p) -
    Additive.ofMul (P.cocycle.1 (r (s 0)) (r (s 1)) (r (s 2)) p) =
      Additive.ofMul (b (r (s 1)) (r (s 2)) p) -
      Additive.ofMul (b (r (s 0)) (r (s 2)) p) + Additive.ofMul (b (r (s 0)) (r (s 1)) p)
  exact (congrArg (· - _) (eq_sub_of_add_eq h₂.symm)).trans (by abel)

/-- Rescaling the lifts `g_{ij}` by continuous scalars `b_{ij}` does not change the
Dixmier–Douady class. -/
theorem ProjectiveBundleCocycle.ddClass_eq_of_rescale [T2Space X] [ParacompactSpace X]
    (P Q : ProjectiveBundleCocycle X ι U n)
    (b : ι → ι → X → ℂˣ) (hb : ∀ i j, ContinuousOn (b i j) (U i ∩ U j))
    (hQ : ∀ i j, ∀ x ∈ U i ∩ U j, (Q.g i j x : Matrix (Fin n) (Fin n) ℂ) =
      (b i j x : ℂ) • (P.g i j x : Matrix (Fin n) (Fin n) ℂ)) :
    Q.ddClass = P.ddClass :=
  congrArg _ (P.obstruction_eq_of_rescale Q b hb hQ)

/-- Over a discrete space all Dixmier–Douady classes vanish. -/
theorem ProjectiveBundleCocycle.ddClass_eq_zero_of_discreteTopology [DiscreteTopology X]
    [ParacompactSpace X]
    (P : ProjectiveBundleCocycle X ι U n) : P.ddClass = 0 :=
  (CechCohomology.subsingleton_of_discreteTopology (X := X) (A := ℤ) 2).elim _ _

end DixmierDouady

noncomputable section PauliBundle

namespace PauliBundle

/-- The Pauli matrix `X = [[0, 1], [1, 0]]`. -/
def xMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The Pauli matrix `Z = [[1, 0], [0, -1]]`. -/
def zMat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem xMat_mul_xMat : xMat * xMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xMat, Matrix.mul_apply, Fin.sum_univ_two]

theorem zMat_mul_zMat : zMat * zMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [zMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- `Z X = -(X Z)`: the Pauli matrices anticommute, the source of the non-trivial cocycle. -/
theorem zMat_mul_xMat : zMat * xMat = -(xMat * zMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [xMat, zMat, Matrix.mul_apply, Fin.sum_univ_two]

theorem xMat_mul_xMat_mul (M : Matrix (Fin 2) (Fin 2) ℂ) : xMat * (xMat * M) = M := by
  rw [← mul_assoc, xMat_mul_xMat, one_mul]

theorem zMat_mul_zMat_mul (M : Matrix (Fin 2) (Fin 2) ℂ) : zMat * (zMat * M) = M := by
  rw [← mul_assoc, zMat_mul_zMat, one_mul]

theorem zMat_mul_xMat_mul (M : Matrix (Fin 2) (Fin 2) ℂ) :
    zMat * (xMat * M) = -(xMat * (zMat * M)) := by
  rw [← mul_assoc, zMat_mul_xMat, neg_mul, mul_assoc]

/-- `X` as an element of `GL(2, ℂ)` (an involution, its own inverse). -/
def xGL : GL (Fin 2) ℂ := ⟨xMat, xMat, xMat_mul_xMat, xMat_mul_xMat⟩

/-- `Z` as an element of `GL(2, ℂ)` (an involution, its own inverse). -/
def zGL : GL (Fin 2) ℂ := ⟨zMat, zMat, zMat_mul_zMat, zMat_mul_zMat⟩

@[simp] theorem val_xGL : (xGL : Matrix (Fin 2) (Fin 2) ℂ) = xMat := rfl

@[simp] theorem val_zGL : (zGL : Matrix (Fin 2) (Fin 2) ℂ) = zMat := rfl

/-- The Pauli element `X^a Z^b ∈ GL(2, ℂ)` of `(a, b) ∈ ℤ/2 × ℤ/2 = Bool × Bool`. -/
def elt : Bool → Bool → GL (Fin 2) ℂ
  | false, false => 1
  | true, false => xGL
  | false, true => zGL
  | true, true => xGL * zGL

/-- The Pauli 2-cocycle `ω(a, b) = (-1)^{a₂ b₁}` on `ℤ/2 × ℤ/2`, as a scalar in `ℂˣ`. -/
def cocycleSign (a b : Bool × Bool) : ℂˣ := cond (a.2 && b.1) (-1) 1

/-- The Pauli relation `X^{a₁} Z^{a₂} · X^{b₁} Z^{b₂} = (-1)^{a₂ b₁} X^{a₁ + b₁} Z^{a₂ + b₂}`,
checked over the `16` pairs. -/
theorem elt_mul (a₁ a₂ b₁ b₂ : Bool) :
    (elt a₁ a₂ * elt b₁ b₂ : Matrix (Fin 2) (Fin 2) ℂ) =
      (cocycleSign (a₁, a₂) (b₁, b₂) : ℂ) •
        (elt (a₁ ^^ b₁) (a₂ ^^ b₂) : Matrix (Fin 2) (Fin 2) ℂ) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [elt, cocycleSign, mul_assoc, xMat_mul_xMat, zMat_mul_zMat, zMat_mul_xMat,
      xMat_mul_xMat_mul, zMat_mul_xMat_mul, neg_smul, one_smul]

/-- `(a + b) + (b + c) = a + c` in `ℤ/2 = Bool`: the lifts `g_{ij} g_{jk}` and `g_{ik}` carry the
same Pauli label. -/
theorem xor_xor_xor_cancel (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- The Čech 2-cocycle identity `c_{ijk} c_{ikl} = c_{jkl} c_{ijl}` for the Pauli cocycle
`c_{ijk} = ω(i - j, j - k)`, i.e. `ω(a, b) ω(a + b, d) = ω(b, d) ω(a, b + d)` (`ω` is bilinear);
checked over the `64` relevant cases. -/
theorem cocycleSign_cocycle (i j k l : Bool × Bool) :
    cocycleSign (i.1 ^^ j.1, i.2 ^^ j.2) (j.1 ^^ k.1, j.2 ^^ k.2) *
        cocycleSign (i.1 ^^ k.1, i.2 ^^ k.2) (k.1 ^^ l.1, k.2 ^^ l.2) =
      cocycleSign (j.1 ^^ k.1, j.2 ^^ k.2) (k.1 ^^ l.1, k.2 ^^ l.2) *
        cocycleSign (i.1 ^^ j.1, i.2 ^^ j.2) (j.1 ^^ l.1, j.2 ^^ l.2) := by
  obtain ⟨i₁, i₂⟩ := i
  obtain ⟨j₁, j₂⟩ := j
  obtain ⟨k₁, k₂⟩ := k
  obtain ⟨l₁, l₂⟩ := l
  cases i₂ <;> cases j₁ <;> cases j₂ <;> cases k₁ <;> cases k₂ <;> cases l₁ <;>
    simp [cocycleSign]

/-- The unit circle `{z : ℂ | ‖z‖ = 1}`, the base of the Pauli bundle. -/
abbrev UnitCircle : Type := Metric.sphere (0 : ℂ) 1

/-- Four open arcs covering the unit circle, indexed by `ℤ/2 × ℤ/2`: `re > -1/2`, `re < 1/2`,
`im > -1/2`, `im < 1/2` (each of angular length `240°`; every triple overlap is non-empty, the
quadruple overlap is empty). -/
def arc : Bool × Bool → Set UnitCircle
  | (false, false) => {w | -1 / 2 < (w : ℂ).re}
  | (true, false) => {w | (w : ℂ).re < 1 / 2}
  | (false, true) => {w | -1 / 2 < (w : ℂ).im}
  | (true, true) => {w | (w : ℂ).im < 1 / 2}

theorem isOpen_arc (i : Bool × Bool) : IsOpen (arc i) := by
  obtain ⟨a, b⟩ := i
  cases a <;> cases b
  · exact isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  · exact isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)
  · exact isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
  · exact isOpen_lt (Complex.continuous_im.comp continuous_subtype_val) continuous_const

theorem iUnion_arc : ⋃ i, arc i = Set.univ := by
  refine Set.eq_univ_iff_forall.2 fun w ↦ Set.mem_iUnion.2 ?_
  rcases lt_or_ge (-1 / 2 : ℝ) (w : ℂ).re with h | h
  · exact ⟨(false, false), show -1 / 2 < (w : ℂ).re from h⟩
  · exact ⟨(true, false), show (w : ℂ).re < 1 / 2 from lt_of_le_of_lt h (by norm_num)⟩

/-- The Pauli bundle over the unit circle: the rank-`2` projective bundle on the four-arc cover
whose `GL(2)`-lifts are the Pauli matrices `g_{ij} = X^{(i-j)₁} Z^{(i-j)₂}` and whose scalar
defect is the Pauli cocycle `c_{ijk} = (-1)^{(i-j)₂ (j-k)₁}`; the lifts are constant, so they are
continuous on the overlaps, and the law `g_{ij} g_{jk} = c_{ijk} g_{ik}` is the Pauli relation
`elt_mul`. Over `S¹` the Dixmier–Douady class is necessarily trivial (`H³(S¹; ℤ) = 0`); the
cocycle itself is not identically `1` (`onCircle_cocycle_pointI`). -/
def onCircle : ProjectiveBundleCocycle UnitCircle (Bool × Bool) arc 2 where
  isOpen := isOpen_arc
  iUnion_eq := iUnion_arc
  g i j _ := elt (i.1 ^^ j.1) (i.2 ^^ j.2)
  continuousOn_g _ _ := continuousOn_const
  cocycle := ⟨fun i j k _ ↦ cocycleSign (i.1 ^^ j.1, i.2 ^^ j.2) (j.1 ^^ k.1, j.2 ^^ k.2),
    fun _ _ _ ↦ continuousOn_const, fun i j k l _ _ ↦ cocycleSign_cocycle i j k l⟩
  g_mul_g i j k _ _ := by
    simpa [xor_xor_xor_cancel] using
      elt_mul (i.1 ^^ j.1) (i.2 ^^ j.2) (j.1 ^^ k.1) (j.2 ^^ k.2)

/-- The point `i` of the unit circle. -/
def pointI : UnitCircle := ⟨Complex.I, by rw [mem_sphere_zero_iff_norm]; exact Complex.norm_I⟩

/-- `i` lies in the triple overlap of the arcs `(0,1)`, `(0,0)`, `(1,0)`: a non-empty triple
overlap. -/
theorem pointI_mem : pointI ∈ arc (false, true) ∩ arc (false, false) ∩ arc (true, false) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp [arc, pointI] <;> norm_num

/-- On the triple `(0,1), (0,0), (1,0)` the Pauli cocycle is `ω((0,1), (1,0)) = (-1)^{1·1} = -1`:
the scalar defect of the lifts is not identically `1`. -/
theorem onCircle_cocycle_pointI :
    onCircle.cocycle.1 (false, true) (false, false) (true, false) pointI = -1 := rfl

end PauliBundle

end PauliBundle

namespace KTheory

/-- A finitely generated projective `ℚ`-module of rank `1` (such as `ℚ`) has nonzero class in
`K₀ ℚ`. Finiteness is needed: the Grothendieck group of ALL projective modules (finiteness dropped from
`FGProj`) vanishes by the Eilenberg swindle `ℚ ⊕ ℚ^{(ℕ)} ≅ ℚ^{(ℕ)}`, so `[ℚ] = 0` there.
Catalogue: qt-def-topological-index-gysin-map-on-k-0-x. -/
theorem K0.cls_ne_zero_of_finrank_eq_one :
    ∀ M : KTheory.FGProj ℚ, Module.finrank ℚ M.1 = 1 → KTheory.K0.cls M ≠ 0 := by
  intro M hM h
  let r : FreeAbelianGroup (FGProj ℚ) →+ ℤ :=
    FreeAbelianGroup.lift (fun M ↦ (Module.finrank ℚ M.1 : ℤ))
  have hr : AddSubgroup.closure (rel ℚ) ≤ r.ker := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨L, M, N, ⟨e⟩, rfl⟩
    have := M.2.1
    have := N.2.1
    simp [r, e.finrank_eq, Module.finrank_prod]
  have := congrArg (QuotientAddGroup.lift _ r hr) h
  simp [K0.cls, r, hM] at this

/-- `K₀ ℚ` is not the zero group (it is, once finiteness is dropped from `FGProj`). -/
theorem K0.nontrivial_rat : Nontrivial (KTheory.K0 ℚ) :=
  nontrivial_of_ne _ 0 <| K0.cls_ne_zero_of_finrank_eq_one
    ⟨ModuleCat.of ℚ ℚ, inferInstanceAs (Module.Finite ℚ ℚ),
      inferInstanceAs (Module.Projective ℚ ℚ)⟩ (Module.finrank_self ℚ)

end KTheory

noncomputable section MutantFloor

namespace PauliBundle

/-- The Pauli projective bundle over a point: `Unit` covered by four copies of itself indexed by
`ℤ/2 × ℤ/2`, with the Pauli lifts `g_{ij} = X^{(i-j)₁} Z^{(i-j)₂}` and the Pauli cocycle
`c_{ijk} = (-1)^{(i-j)₂ (j-k)₁}` (the fibre of `onCircle` at a point of a triple overlap). -/
def onPoint : ProjectiveBundleCocycle Unit (Bool × Bool) (fun _ ↦ Set.univ) 2 where
  isOpen _ := isOpen_univ
  iUnion_eq := Set.iUnion_const _
  g i j _ := elt (i.1 ^^ j.1) (i.2 ^^ j.2)
  continuousOn_g _ _ := continuousOn_const
  cocycle := ⟨fun i j k _ ↦ cocycleSign (i.1 ^^ j.1, i.2 ^^ j.2) (j.1 ^^ k.1, j.2 ^^ k.2),
    fun _ _ _ ↦ continuousOn_const, fun i j k l _ _ ↦ cocycleSign_cocycle i j k l⟩
  g_mul_g i j k _ _ := by
    simpa [xor_xor_xor_cancel] using
      elt_mul (i.1 ^^ j.1) (i.2 ^^ j.2) (j.1 ^^ k.1) (j.2 ^^ k.2)

end PauliBundle

/-- On the Pauli bundle over a point, `g_{ij} = Z`, `g_{jk} = X`, `g_{ik} = XZ` and the scalar
defect is `c_{ijk} = -1`, because `ZX = -(XZ)`: the law is `g_{ij} g_{jk} = c_{ijk} g_{ik}`.
Defect caught: the opposite composition order `g_{jk} g_{ij} = c_{ijk} g_{ik}` forces
`c_{ijk} = +1` on these lifts (the two orders agree when the lifts commute, e.g. in rank `1`).
Catalogue: qt-def-dixmier-douady-class. -/
theorem ProjectiveBundleCocycle.exists_pauli_cocycle_eq_neg_one :
    ∃ P : ProjectiveBundleCocycle Unit (Bool × Bool) (fun _ ↦ Set.univ) 2,
      (P.g (false, true) (false, false) () : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 0, -1] ∧
      (P.g (false, false) (true, false) () : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 1, 0] ∧
      (P.g (false, true) (true, false) () : Matrix (Fin 2) (Fin 2) ℂ) = !![0, -1; 1, 0] ∧
      (P.cocycle.1 (false, true) (false, false) (true, false) () : ℂ) = -1 := by
  refine ⟨PauliBundle.onPoint, rfl, rfl, ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [PauliBundle.onPoint, PauliBundle.elt, PauliBundle.xMat, PauliBundle.zMat,
        Matrix.mul_apply, Fin.sum_univ_two]
  · simp [PauliBundle.onPoint, PauliBundle.cocycleSign]

end MutantFloor
