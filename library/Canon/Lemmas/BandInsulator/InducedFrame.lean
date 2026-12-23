import Canon.Lemmas.BandInsulator.TwistFrame

/-!
# The induced frame

A twisting whose distinguished subgroup has finite index acts on a trivial bundle by monomial
matrices, one block for each coset, and every graded twisted bundle over a compact base embeds
equivariantly in such a bundle with a diagonal gradation.

## Main definitions

* `KTheory.monoMat`: a monomial matrix.
* `KTheory.inducedFrame`, `KTheory.inducedSign`: the induced frame and its gradation.

## Main results

* `KTheory.exists_graded_embedding`: graded twisted bundles embed into induced frames.
-/

noncomputable section

open Matrix Bundle AltlandZirnbauer

namespace KTheory

open FreeFermion (cj cjVec sgn Embedding)

/-- Conjugation of a number by a flag. -/
def cjNum (b : Bool) (z : ℂ) : ℂ := bif b then (starRingEnd ℂ) z else z

/-- Conjugation of a number is multiplicative. -/
lemma cjNum_mul (b : Bool) (z w : ℂ) : cjNum b (z * w) = cjNum b z * cjNum b w := by
  cases b <;> simp [cjNum]

/-- Two conjugations of a number. -/
lemma cjNum_cjNum (a b : Bool) (z : ℂ) : cjNum a (cjNum b z) = cjNum (a ^^ b) z := by
  cases a <;> cases b <;> simp [cjNum]

/-- Conjugation keeps signs. -/
lemma cjNum_sgn (b : Bool) (s : ℤˣ) : cjNum b (sgn s) = sgn s := by
  cases b <;> simp [cjNum]

section Mono

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The monomial matrix sending the `j`-th basis vector to `a j` times the `σ j`-th. -/
def monoMat (σ : n → n) (a : n → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => if i = σ j then a j else 0

omit [Fintype n] in
/-- Conjugation of a monomial matrix. -/
lemma cj_monoMat (b : Bool) (σ : n → n) (a : n → ℂ) :
    cj b (monoMat σ a) = monoMat σ fun j => cjNum b (a j) := by
  cases b
  · rfl
  · ext i j
    simp only [cj, cond_true, Matrix.map_apply, monoMat, Matrix.of_apply, cjNum]
    split_ifs <;> simp

/-- Products of monomial matrices. -/
lemma monoMat_mul (σ σ' : n → n) (a a' : n → ℂ) :
    monoMat σ a * monoMat σ' a' = monoMat (σ ∘ σ') fun j => a (σ' j) * a' j := by
  ext i j
  simp [monoMat, mul_apply, ite_mul]

omit [Fintype n] in
/-- A monomial matrix along the identity is diagonal. -/
lemma monoMat_id (a : n → ℂ) : monoMat id a = diagonal a := by
  ext i j
  rcases eq_or_ne i j with rfl | h <;> simp [monoMat, diagonal, *]

/-- The entries of the image of a vector. -/
lemma monoMat_mulVec {σ : n → n} (hσ : σ.Injective) (a : n → ℂ) (v : n → ℂ) (j : n) :
    (monoMat σ a *ᵥ v) (σ j) = a j * v j := by
  simp [monoMat, mulVec, dotProduct, hσ.eq_iff, eq_comm (a := j)]

/-- A monomial matrix with phases is unitary. -/
lemma monoMat_unitary {σ : n → n} (hσ : σ.Injective) (a : n → ℂ)
    (ha : ∀ j, (starRingEnd ℂ) (a j) * a j = 1) : (monoMat σ a)ᴴ * monoMat σ a = 1 := by
  ext i j
  simp only [mul_apply, conjTranspose_apply, monoMat, Matrix.of_apply]
  rcases eq_or_ne i j with rfl | h
  · simp [ha]
  · simp [hσ.eq_iff, h, Ne.symm h]

end Mono

variable (τ : EquivariantTwist)

/-- The coset of a lift. -/
def coset (e : τ.extension.carrier) : τ.sym ⧸ τ.kernel :=
  QuotientGroup.mk (τ.extension.ext.rightHom e)

/-- A lift of each coset. -/
def cosetSec (q : τ.sym ⧸ τ.kernel) : τ.extension.carrier :=
  (τ.extension.ext.rightHom_surjective q.out).choose

/-- The chosen lift lies in its coset. -/
lemma coset_cosetSec (q : τ.sym ⧸ τ.kernel) : coset τ (cosetSec τ q) = q := by
  rw [coset, cosetSec, (τ.extension.ext.rightHom_surjective q.out).choose_spec]
  exact q.out_eq

instance : τ.kernel.Normal := τ.normal

/-- Cosets multiply. -/
lemma coset_mul (e e' : τ.extension.carrier) : coset τ (e * e') = coset τ e * coset τ e' := by
  simp [coset]

/-- The element of the preimage of the kernel by which `e` moves the lift of `q`. -/
def cosetStep (q : τ.sym ⧸ τ.kernel) (e : τ.extension.carrier) : τ.extension.carrier :=
  (cosetSec τ (coset τ e * q))⁻¹ * e * cosetSec τ q

/-- The step lies over the kernel. -/
lemma cosetStep_mem (q : τ.sym ⧸ τ.kernel) (e : τ.extension.carrier) :
    τ.extension.ext.rightHom (cosetStep τ q e) ∈ τ.kernel := by
  rw [← QuotientGroup.eq_one_iff]
  show coset τ (cosetStep τ q e) = 1
  have hinv : ∀ f, coset τ f⁻¹ = (coset τ f)⁻¹ := fun f => by simp [coset]
  rw [cosetStep, coset_mul, coset_mul, hinv, coset_cosetSec, coset_cosetSec]
  group

open Classical in
/-- The phase by which an element over the kernel acts. -/
def kernelPhase (h : τ.extension.carrier) : C(τ.space, ℂ) :=
  if hk : τ.extension.ext.rightHom h ∈ τ.kernel then
    ⟨fun x => ((τ.scalar ⟨_, hk⟩ x : Circle) : ℂ) *
      (Function.invFun τ.extension.ext.inl ((τ.lift ⟨_, hk⟩)⁻¹ * h) : Circle), by fun_prop⟩
  else 1

/-- The phase of a product of a distinguished lift and a scalar. -/
lemma kernelPhase_eq (n : τ.kernel) (z : Circle) (x : τ.space) :
    kernelPhase τ (τ.lift n * τ.extension.ext.inl z) x = (τ.scalar n x : ℂ) * (z : ℂ) := by
  have hr : τ.extension.ext.rightHom (τ.lift n * τ.extension.ext.inl z) = n := by
    simp [τ.rightHom_lift]
  have hk : τ.extension.ext.rightHom (τ.lift n * τ.extension.ext.inl z) ∈ τ.kernel := hr ▸ n.2
  rw [kernelPhase, dif_pos hk]
  suffices ∀ n' : τ.kernel, n' = n → (τ.scalar n' x : ℂ) * (Function.invFun τ.extension.ext.inl
      ((τ.lift n')⁻¹ * (τ.lift n * τ.extension.ext.inl z)) : Circle) =
      (τ.scalar n x : ℂ) * (z : ℂ) from this _ (Subtype.ext hr)
  rintro _ rfl
  rw [inv_mul_cancel_left, Function.leftInverse_invFun τ.extension.ext.inl_injective z]

/-- Elements over the kernel are lifts times scalars. -/
lemma exists_lift_mul_inl {h : τ.extension.carrier}
    (hk : τ.extension.ext.rightHom h ∈ τ.kernel) :
    ∃ (n : τ.kernel) (z : Circle), h = τ.lift n * τ.extension.ext.inl z := by
  have : (τ.lift ⟨_, hk⟩)⁻¹ * h ∈ τ.extension.ext.inl.range := by
    rw [τ.extension.ext.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv,
      τ.rightHom_lift]
    exact inv_mul_cancel _
  obtain ⟨z, hz⟩ := this
  exact ⟨⟨_, hk⟩, z, by rw [hz, mul_inv_cancel_left]⟩

/-- The phase is multiplicative. -/
lemma kernelPhase_mul {h h' : τ.extension.carrier} (hk : τ.extension.ext.rightHom h ∈ τ.kernel)
    (hk' : τ.extension.ext.rightHom h' ∈ τ.kernel) (x : τ.space) :
    kernelPhase τ (h * h') x = kernelPhase τ h x * kernelPhase τ h' x := by
  obtain ⟨n, z, rfl⟩ := exists_lift_mul_inl τ hk
  obtain ⟨n', z', rfl⟩ := exists_lift_mul_inl τ hk'
  have hcomm : τ.extension.ext.inl z * τ.lift n' = τ.lift n' * τ.extension.ext.inl z := by
    have h := τ.extension.conj_inl (τ.lift n') z
    rw [τ.rightHom_lift, τ.antilinearSign_kernel _ n'.2, signAct, Units.val_one, zpow_one,
      mul_inv_eq_iff_eq_mul] at h
    exact h.symm
  rw [show τ.lift n * τ.extension.ext.inl z * (τ.lift n' * τ.extension.ext.inl z') =
      τ.lift (n * n') * τ.extension.ext.inl (z * z') by
    rw [map_mul, map_mul, mul_assoc, ← mul_assoc (τ.extension.ext.inl z), hcomm, mul_assoc,
      mul_assoc]]
  rw [kernelPhase_eq, kernelPhase_eq, kernelPhase_eq, τ.scalar_mul]
  push_cast
  ring

/-- The phase has modulus one. -/
lemma conj_kernelPhase_mul (h : τ.extension.carrier) (x : τ.space) :
    (starRingEnd ℂ) (kernelPhase τ h x) * kernelPhase τ h x = 1 := by
  by_cases hk : τ.extension.ext.rightHom h ∈ τ.kernel
  · obtain ⟨n, z, rfl⟩ := exists_lift_mul_inl τ hk
    rw [kernelPhase_eq, ← Circle.coe_mul, ← Complex.normSq_eq_conj_mul_self]
    simp
  · rw [kernelPhase, dif_neg hk]
    simp

/-- The point over which the block of `q` is read. -/
abbrev basePoint (q : τ.sym ⧸ τ.kernel) : C(τ.space, τ.space) := τ.liftAct (cosetSec τ q)⁻¹

/-- Moving a point moves the blocks. -/
lemma basePoint_step (q : τ.sym ⧸ τ.kernel) (e : τ.extension.carrier) (x : τ.space) :
    basePoint τ (coset τ e * q) (τ.liftAct e x) = basePoint τ q x := by
  rw [basePoint, basePoint, ← τ.liftAct_mul,
    show (cosetSec τ (coset τ e * q))⁻¹ * e = cosetStep τ q e * (cosetSec τ q)⁻¹ by
      simp [cosetStep, mul_assoc], τ.liftAct_mul]
  exact τ.act_kernel _ (cosetStep_mem τ q e) _

variable [Fintype (τ.sym ⧸ τ.kernel)] [DecidableEq (τ.sym ⧸ τ.kernel)]
  (m : Type) [Fintype m] [DecidableEq m]

/-- The permutation of the blocks by a lift. -/
def blockPerm (e : τ.extension.carrier) (j : (τ.sym ⧸ τ.kernel) × m) : (τ.sym ⧸ τ.kernel) × m :=
  (coset τ e * j.1, j.2)

omit [Fintype (τ.sym ⧸ τ.kernel)] [DecidableEq (τ.sym ⧸ τ.kernel)] [Fintype m]
  [DecidableEq m] in
/-- The permutation is injective. -/
lemma blockPerm_injective (e : τ.extension.carrier) : (blockPerm τ m e).Injective := fun a b h =>
  Prod.ext (mul_left_cancel (congrArg Prod.fst h : coset τ e * a.1 = coset τ e * b.1))
    (congrArg Prod.snd (h : (coset τ e * a.1, a.2) = (coset τ e * b.1, b.2)) :)

/-- The entry of the induced frame in the column `j`. -/
def blockPhase (e : τ.extension.carrier) (x : τ.space) (j : (τ.sym ⧸ τ.kernel) × m) : ℂ :=
  cjNum (τ.antiFlag (cosetSec τ (coset τ e * j.1)))
    (kernelPhase τ (cosetStep τ j.1 e) (basePoint τ j.1 x))

omit [Fintype (τ.sym ⧸ τ.kernel)] [DecidableEq (τ.sym ⧸ τ.kernel)] in
/-- The flags of the two lifts of the blocks differ by that of the moving lift. -/
lemma antiFlag_cosetSec (q : τ.sym ⧸ τ.kernel) (e : τ.extension.carrier) :
    τ.antiFlag (cosetSec τ (coset τ e * q)) = (τ.antiFlag e ^^ τ.antiFlag (cosetSec τ q)) := by
  rw [← τ.antiFlag_mul, show e * cosetSec τ q = cosetSec τ (coset τ e * q) * cosetStep τ q e by
    simp [cosetStep, mul_assoc], τ.antiFlag_mul]
  simp [EquivariantTwist.antiFlag, τ.antilinearSign_kernel _ (cosetStep_mem τ q e)]

/-- The induced action on `(τ.sym ⧸ τ.kernel) × m` copies of `ℂ`. -/
def inducedFrame : TwistFrame τ ((τ.sym ⧸ τ.kernel) × m) where
  U e := ⟨fun x => monoMat (blockPerm τ m e) (blockPhase τ m e x), continuous_matrix fun i j => by
    show Continuous fun x => if i = blockPerm τ m e j then blockPhase τ m e x j else 0
    split_ifs
    · unfold blockPhase cjNum
      cases τ.antiFlag (cosetSec τ (coset τ e * j.1)) <;> simp only [cond_true, cond_false]
      · fun_prop
      · fun_prop
    · exact continuous_const⟩
  unitary e x := monoMat_unitary (blockPerm_injective τ m e) _ fun j => by
    show (starRingEnd ℂ) (blockPhase τ m e x j) * blockPhase τ m e x j = 1
    unfold blockPhase cjNum
    cases τ.antiFlag (cosetSec τ (coset τ e * j.1))
    · exact conj_kernelPhase_mul τ _ _
    · simp [mul_comm _ ((starRingEnd ℂ) (kernelPhase τ _ _)), conj_kernelPhase_mul]
  mul e e' x := by
    show monoMat (blockPerm τ m (e * e')) (blockPhase τ m (e * e') x) =
      monoMat (blockPerm τ m e) (blockPhase τ m e (τ.liftAct e' x)) *
        cj (τ.antiFlag e) (monoMat (blockPerm τ m e') (blockPhase τ m e' x))
    rw [cj_monoMat, monoMat_mul]
    congr 1
    · funext j; simp [blockPerm, coset_mul, mul_assoc]
    · funext j
      simp only [blockPhase, blockPerm, basePoint_step, cjNum_cjNum]
      rw [← antiFlag_cosetSec τ, ← cjNum_mul, coset_mul, mul_assoc]
      congr 1
      rw [← kernelPhase_mul τ (cosetStep_mem τ _ e) (cosetStep_mem τ _ e')]
      congr 1
      simp [cosetStep, coset_mul, mul_assoc]
  inl z x := by
    have hc : coset τ (τ.extension.ext.inl z) = 1 := by simp [coset]
    show monoMat _ _ = (z : ℂ) • (1 : Matrix _ _ ℂ)
    rw [show blockPerm τ m (τ.extension.ext.inl z) = id from funext fun j => by
      simp [blockPerm, hc], monoMat_id, smul_one_eq_diagonal]
    congr 1
    funext j
    have h := τ.extension.conj_inl (cosetSec τ j.1)⁻¹ z
    simp only [inv_inv, map_inv, Int.units_inv_eq_self] at h
    have hs : cosetStep τ j.1 (τ.extension.ext.inl z) = τ.lift 1 * τ.extension.ext.inl
        (signAct (τ.antilinearSign (τ.extension.ext.rightHom (cosetSec τ j.1))) z) := by
      rw [cosetStep, hc, one_mul, map_one, one_mul, h]
    simp only [blockPhase, hc, one_mul, hs, kernelPhase_eq]
    rcases Int.units_eq_one_or
      (τ.antilinearSign (τ.extension.ext.rightHom (cosetSec τ j.1))) with ha | ha
    · have h1 : τ.scalar 1 (basePoint τ j.1 x) = 1 :=
        mul_eq_left.1 ((τ.scalar_mul 1 1 _).symm.trans (by rw [one_mul]))
      simp [EquivariantTwist.antiFlag, ha, cjNum, h1, signAct]
    · have h1 : τ.scalar 1 (basePoint τ j.1 x) = 1 :=
        mul_eq_left.1 ((τ.scalar_mul 1 1 _).symm.trans (by rw [one_mul]))
      simp [EquivariantTwist.antiFlag, ha, cjNum, h1, signAct, ← Circle.coe_inv_eq_conj]
  lift k x := by
    have hc : coset τ (τ.lift k) = 1 := by
      simp [coset, τ.rightHom_lift, QuotientGroup.eq_one_iff]
    show monoMat _ _ = (τ.scalar k x : ℂ) • (1 : Matrix _ _ ℂ)
    rw [show blockPerm τ m (τ.lift k) = id from funext fun j => by
      simp [blockPerm, hc], monoMat_id, smul_one_eq_diagonal]
    congr 1
    funext j
    set g := τ.extension.ext.rightHom (cosetSec τ j.1)⁻¹ with hg
    have h := τ.conj_lift (cosetSec τ j.1)⁻¹ k
    rw [inv_inv] at h
    have hs : cosetStep τ j.1 (τ.lift k) =
        τ.lift ⟨g * k * g⁻¹, τ.normal.conj_mem k k.2 g⟩ * τ.extension.ext.inl 1 := by
      rw [cosetStep, hc, one_mul, map_one, mul_one, h]
    simp only [blockPhase, hc, one_mul, hs, kernelPhase_eq, Circle.coe_one, mul_one]
    rw [show basePoint τ j.1 x = τ.act g x from rfl, τ.scalar_conj g k x]
    have ha : τ.antilinearSign g =
        τ.antilinearSign (τ.extension.ext.rightHom (cosetSec τ j.1)) := by
      rw [hg, map_inv, map_inv, Int.units_inv_eq_self]
    rcases Int.units_eq_one_or
      (τ.antilinearSign (τ.extension.ext.rightHom (cosetSec τ j.1))) with hb | hb <;>
      simp [EquivariantTwist.antiFlag, ha, hb, cjNum, signAct, ← Circle.coe_inv_eq_conj]

/-- The diagonal gradation of the induced frame from signs of the rows. -/
def inducedSign (d : m → ℤˣ) : Matrix ((τ.sym ⧸ τ.kernel) × m) ((τ.sym ⧸ τ.kernel) × m) ℂ :=
  diagonal fun j => sgn (τ.parity (cosetSec τ j.1) * d j.2)

omit [Fintype (τ.sym ⧸ τ.kernel)] [Fintype m] in
/-- The diagonal gradation is Hermitian. -/
lemma isHermitian_inducedSign (d : m → ℤˣ) : (inducedSign τ m d).IsHermitian :=
  isHermitian_diagonal_iff.2 fun _ => FreeFermion.conj_sgn _

/-- The diagonal gradation squares to one. -/
lemma inducedSign_mul_self (d : m → ℤˣ) : inducedSign τ m d * inducedSign τ m d = 1 := by
  rw [inducedSign, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg diagonal (funext fun j => FreeFermion.sgn_mul_self _)

/-- The diagonal gradation has the parity. -/
lemma isOdd_inducedSign (d : m → ℤˣ) :
    (inducedFrame τ m).IsOdd fun _ => inducedSign τ m d := by
  refine ⟨continuous_const, fun e x => ?_⟩
  show monoMat _ _ * cj _ (inducedSign τ m d) =
    sgn (τ.parity e) • (inducedSign τ m d * monoMat _ _)
  rw [inducedSign, ← monoMat_id, cj_monoMat, monoMat_mul, monoMat_mul]
  ext i j
  simp only [monoMat, Matrix.of_apply, Matrix.smul_apply, Function.comp, id, cjNum_sgn,
    smul_eq_mul]
  split_ifs with h
  · have hp : τ.parity (cosetSec τ (blockPerm τ m e j).1) =
        τ.parity e * τ.parity (cosetSec τ j.1) := by
      simp only [blockPerm, EquivariantTwist.parity]
      rw [← map_mul, ← map_mul, show e * cosetSec τ j.1 =
        cosetSec τ (coset τ e * j.1) * cosetStep τ j.1 e by simp [cosetStep, mul_assoc], map_mul,
        map_mul, τ.paritySign_kernel _ (cosetStep_mem τ j.1 e), mul_one]
    rw [hp, FreeFermion.sgn_mul, FreeFermion.sgn_mul, FreeFermion.sgn_mul]
    show _ = sgn (τ.parity e) *
      (sgn (τ.parity e) * sgn (τ.parity (cosetSec τ j.1)) * sgn (d (blockPerm τ m e j).2) * _)
    rw [show (blockPerm τ m e j).2 = j.2 from rfl]
    linear_combination (-(blockPhase τ m e x j * sgn (τ.parity (cosetSec τ j.1)) * sgn (d j.2))) *
      FreeFermion.sgn_mul_self (τ.parity e)
  · simp

variable {τ m}

/-- A unitary semilinear map carrying one range onto another intertwines their projections. -/
lemma projTo_intertwine {k : Type} [Fintype k] [DecidableEq k] {V W : Type} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup W] [Module ℂ W] {U : Matrix k k ℂ} (hU : Uᴴ * U = 1) (b : Bool)
    (f : V →ₗ[ℂ] (k → ℂ)) (f' : W →ₗ[ℂ] (k → ℂ)) (a : V → W) (ha : Function.Surjective a)
    (h : ∀ v, f' (a v) = U *ᵥ cjVec b (f v)) :
    U * cj b (FreeFermion.projTo (LinearMap.range f)) =
      FreeFermion.projTo (LinearMap.range f') * U := by
  have hp := FreeFermion.isProjTo_projTo (LinearMap.range f)
  set P := FreeFermion.projTo (LinearMap.range f)
  have hU' := mul_eq_one_comm.1 hU
  suffices key : U * cj b P * Uᴴ = FreeFermion.projTo (LinearMap.range f') by
    rw [← key, Matrix.mul_assoc, hU, Matrix.mul_one]
  refine FreeFermion.IsProjTo.unique ⟨isHermitian_mul_mul_conjTranspose _
    (FreeFermion.isHermitian_cj _ hp.herm), ?_, fun v => ⟨fun hv => ?_, ?_⟩⟩
    (FreeFermion.isProjTo_projTo _)
  · calc U * cj b P * Uᴴ * (U * cj b P * Uᴴ) = U * cj b P * (Uᴴ * U) * (cj b P * Uᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hU, Matrix.mul_one, Matrix.mul_assoc, ← Matrix.mul_assoc (cj _ P),
            ← FreeFermion.cj_mul, hp.idem, Matrix.mul_assoc]
  · have h1 := congrArg (Uᴴ *ᵥ ·) hv
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, hU, Matrix.one_mul] at h1
    have h2 := congrArg (cjVec b) h1
    rw [← mulVec_mulVec, ← FreeFermion.cj_mulVec, FreeFermion.cj_cj] at h2
    obtain ⟨w, hw⟩ := (hp.fixed _).1 h2
    exact ⟨a w, by rw [h, hw, FreeFermion.cjVec_cjVec, mulVec_mulVec, hU', one_mulVec]⟩
  · rintro ⟨w', rfl⟩
    obtain ⟨w, rfl⟩ := ha w'
    rw [h, mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one, ← mulVec_mulVec,
      FreeFermion.cj_mulVec, (hp.fixed _).2 ⟨w, rfl⟩]

omit [Fintype (τ.sym ⧸ τ.kernel)] [DecidableEq (τ.sym ⧸ τ.kernel)] in
/-- Equal lifts act equally on a twisted bundle. -/
lemma op_congr {k : Type} [Fintype k] (E : TwistedBundle τ) (f : Embedding E.bundle k)
    {e e' : τ.extension.carrier} (he : e = e') {x y y' : τ.space}
    (hy : y = τ.liftAct e x) (hy' : y' = τ.liftAct e' x) (v : E.bundle.E x) :
    f.map y (E.op e hy v) = f.map y' (E.op e' hy' v) := by
  subst he
  subst hy hy'
  rfl

omit [Fintype (τ.sym ⧸ τ.kernel)] [DecidableEq (τ.sym ⧸ τ.kernel)] in
/-- The unit acts as the identity on a twisted bundle. -/
lemma op_one (E : TwistedBundle τ) {x : τ.space} (h : x = τ.liftAct 1 x) (v : E.bundle.E x) :
    E.op 1 h v = v := by
  have key : ∀ e, e = τ.extension.ext.inl 1 → ∀ (hx : x = τ.liftAct e x), E.op e hx v = v := by
    rintro _ rfl hx
    simp [E.op_inl 1 hx v]
  exact key 1 (map_one _).symm h

omit [Fintype (τ.sym ⧸ τ.kernel)] [DecidableEq (τ.sym ⧸ τ.kernel)] in
/-- Every lift acts bijectively. -/
lemma op_bijective (E : TwistedBundle τ) (e : τ.extension.carrier) {x y : τ.space}
    (h : y = τ.liftAct e x) : Function.Bijective (E.op e h) := by
  have h' : x = τ.liftAct e⁻¹ y := by
    subst h
    rw [← τ.liftAct_mul, inv_mul_cancel]
    simp [EquivariantTwist.liftAct, τ.act_one]
  have key : ∀ {z : τ.space} (e' : τ.extension.carrier), e' = 1 → ∀ (hz : z = τ.liftAct e' z) w,
      E.op e' hz w = w := by
    rintro z _ rfl hz w
    exact op_one E hz w
  refine Function.bijective_iff_has_inverse.2 ⟨E.op e⁻¹ h', fun v => ?_, fun w => ?_⟩
  · rw [← E.op_mul e⁻¹ e h h' (by simp [τ.act_one])]
    exact key _ (inv_mul_cancel e) _ _
  · rw [← E.op_mul e e⁻¹ h' h (by simp [τ.act_one])]
    exact key _ (mul_inv_cancel e) _ _

omit [Fintype (τ.sym ⧸ τ.kernel)] [DecidableEq (τ.sym ⧸ τ.kernel)] in
/-- Elements over the kernel act by their phases. -/
lemma op_kernel (E : TwistedBundle τ) {h : τ.extension.carrier}
    (hk : τ.extension.ext.rightHom h ∈ τ.kernel) {x : τ.space} (hx : x = τ.liftAct h x)
    (v : E.bundle.E x) : E.op h hx v = kernelPhase τ h x • v := by
  obtain ⟨n, z, rfl⟩ := exists_lift_mul_inl τ hk
  rw [E.op_mul _ _ (τ.liftAct_inl z x).symm (τ.liftAct_lift n x).symm hx, E.op_inl, E.op_lift,
    kernelPhase_eq, smul_smul]

variable (E : TwistedBundle τ) (f : Embedding E.bundle m)

/-- The coordinate of a vector in the block of `q`. -/
def blockCoord (x : τ.space) (v : E.bundle.E x) (j : (τ.sym ⧸ τ.kernel) × m) : ℂ :=
  cjNum (τ.antiFlag (cosetSec τ j.1))
    (f.map (basePoint τ j.1 x) (E.op (cosetSec τ j.1)⁻¹ rfl v) j.2)

/-- The embedding into the induced frame. -/
def inducedEmbedding : Embedding E.bundle ((τ.sym ⧸ τ.kernel) × m) where
  map x :=
    { toFun := blockCoord E f x
      map_add' := fun v w => funext fun j => by
        simp only [blockCoord, Pi.add_apply]
        rw [(congrArg (f.map (basePoint τ j.1 x))
          (map_add (E.op (cosetSec τ j.1)⁻¹ rfl) v w) :).trans
          (map_add (f.map (basePoint τ j.1 x)) _ _), Pi.add_apply]
        unfold cjNum
        cases τ.antiFlag (cosetSec τ j.1) <;> simp
      map_smul' := fun r v => funext fun j => by
        simp only [blockCoord, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [(congrArg (f.map (basePoint τ j.1 x))
          (LinearMap.map_smulₛₗ (E.op (cosetSec τ j.1)⁻¹ rfl) r v) :).trans
            (LinearMap.map_smul (f.map (basePoint τ j.1 x)) _ _), Pi.smul_apply, smul_eq_mul,
          τ.signConj_apply]
        have : τ.antiFlag (cosetSec τ j.1)⁻¹ = τ.antiFlag (cosetSec τ j.1) := by
          simp [EquivariantTwist.antiFlag]
        rw [this]
        unfold cjNum
        cases τ.antiFlag (cosetSec τ j.1) <;> simp }
  inj x v w hvw := by
    refine (op_bijective E (cosetSec τ 1)⁻¹ (x := x) (y := basePoint τ 1 x) rfl).1
      (f.inj _ (funext fun i => ?_))
    have := congrFun hvw ((1 : τ.sym ⧸ τ.kernel), i)
    simp only [LinearMap.coe_mk, AddHom.coe_mk, blockCoord] at this
    unfold cjNum at this
    cases hb : τ.antiFlag (cosetSec τ 1) <;> simp only [hb, cond_true, cond_false] at this
    · exact this
    · exact (starRingEnd ℂ).injective this
  continuous := continuous_pi fun j => by
    have hc : Continuous fun p : TotalSpace ℂ E.bundle.E =>
        f.map (basePoint τ j.1 p.proj) (E.op (cosetSec τ j.1)⁻¹ rfl p.snd) j.2 :=
      (continuous_apply j.2).comp (f.continuous.comp (E.continuous_op (cosetSec τ j.1)⁻¹))
    show Continuous fun p : TotalSpace ℂ E.bundle.E => blockCoord E f p.proj p.snd j
    unfold blockCoord cjNum
    cases τ.antiFlag (cosetSec τ j.1)
    · exact hc
    · exact Complex.continuous_conj.comp hc

/-- The embedding intertwines the actions. -/
lemma inducedEmbedding_equivariant (e : τ.extension.carrier) {x y : τ.space}
    (h : y = τ.liftAct e x) (v : E.bundle.E x) :
    (inducedEmbedding E f).map y (E.op e h v) =
      (inducedFrame τ m).U e x *ᵥ cjVec (τ.antiFlag e) ((inducedEmbedding E f).map x v) := by
  funext i
  obtain ⟨j, rfl⟩ : ∃ j, blockPerm τ m e j = i := ⟨((coset τ e)⁻¹ * i.1, i.2), by simp [blockPerm]⟩
  show blockCoord E f y (E.op e h v) (blockPerm τ m e j) =
    (monoMat (blockPerm τ m e) (blockPhase τ m e x) *ᵥ cjVec _ (blockCoord E f x v)) _
  rw [monoMat_mulVec (blockPerm_injective τ m e)]
  have hcj : cjVec (τ.antiFlag e) (blockCoord E f x v) j =
      cjNum (τ.antiFlag e) (blockCoord E f x v j) := by
    cases τ.antiFlag e <;> rfl
  rw [hcj]
  show cjNum (τ.antiFlag (cosetSec τ (coset τ e * j.1)))
      (f.map (basePoint τ (coset τ e * j.1) y)
        (E.op (cosetSec τ (coset τ e * j.1))⁻¹ rfl (E.op e h v)) j.2) =
    cjNum (τ.antiFlag (cosetSec τ (coset τ e * j.1)))
      (kernelPhase τ (cosetStep τ j.1 e) (basePoint τ j.1 x)) *
      cjNum (τ.antiFlag e) (cjNum (τ.antiFlag (cosetSec τ j.1))
        (f.map (basePoint τ j.1 x) (E.op (cosetSec τ j.1)⁻¹ rfl v) j.2))
  rw [cjNum_cjNum, ← antiFlag_cosetSec τ, ← cjNum_mul]
  congr 1
  set q := j.1
  have hp : basePoint τ q x = τ.liftAct (cosetStep τ q e) (basePoint τ q x) :=
    (τ.act_kernel _ (cosetStep_mem τ q e) _).symm
  rw [← E.op_mul _ e h rfl (by rw [h]; exact (τ.liftAct_mul _ _ _).symm),
    op_congr E f (show (cosetSec τ (coset τ e * q))⁻¹ * e =
      cosetStep τ q e * (cosetSec τ q)⁻¹ by simp [cosetStep, mul_assoc]) _
      (hp.trans (τ.liftAct_mul _ _ x).symm),
    E.op_mul _ _ rfl hp, op_kernel E (cosetStep_mem τ q e), map_smul, Pi.smul_apply, smul_eq_mul]

/-- The embedding intertwines a gradation with the diagonal one. -/
lemma inducedEmbedding_gradation (η : E.Gradation) (d : m → ℤˣ)
    (hf : ∀ x (v : E.bundle.E x) i, f.map x (η.toFun x v) i = sgn (d i) * f.map x v i)
    (x : τ.space) (v : E.bundle.E x) :
    (inducedEmbedding E f).map x (η.toFun x v) =
      inducedSign τ m d *ᵥ (inducedEmbedding E f).map x v := by
  funext j
  show blockCoord E f x (η.toFun x v) j = _
  rw [inducedSign, mulVec_diagonal]
  show _ = _ * blockCoord E f x v j
  rw [blockCoord, η.op_toFun, map_smul, Pi.smul_apply, hf, smul_eq_mul, blockCoord,
    show τ.paritySign (τ.extension.ext.rightHom (cosetSec τ j.1)⁻¹) =
      τ.parity (cosetSec τ j.1) by simp [EquivariantTwist.parity], cjNum_mul, cjNum_mul,
    FreeFermion.sgn_mul, cjNum_sgn, mul_assoc]
  exact congrArg (_ * ·) (congrArg (· * _) (cjNum_sgn _ _))

/-- **Graded twisted bundles embed into induced frames.** -/
theorem exists_graded_embedding [CompactSpace τ.space] [T2Space τ.space] (η : E.Gradation) :
    ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n) (M : TwistFrame τ n) (G : Matrix n n ℂ)
      (e : Embedding E.bundle n), G.IsHermitian ∧ G * G = 1 ∧ M.IsOdd (fun _ => G) ∧
      (∀ (g : τ.extension.carrier) {x y : τ.space} (h : y = τ.liftAct g x) (v : E.bundle.E x),
        e.map y (E.op g h v) = M.U g x *ᵥ cjVec (τ.antiFlag g) (e.map x v)) ∧
      (∀ x v, e.map x (η.toFun x v) = G *ᵥ e.map x v) ∧
      M.IsEven e.proj ∧ ∀ x, G * e.proj x = e.proj x * G := by
  obtain ⟨k, ⟨j₀⟩⟩ := FreeFermion.exists_embedding E.bundle
  let j : Embedding E.bundle (Fin k ⊕ Fin k) :=
    { map := fun x =>
        (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin k) ℂ ℂ).symm.toLinearMap.comp
        (((j₀.map x).comp (LinearMap.id + η.toFun x)).prod
          ((j₀.map x).comp (LinearMap.id - η.toFun x)))
      inj := fun x v w hvw => by
        refine j₀.inj x
          (smul_right_injective (Fin k → ℂ) (two_ne_zero (α := ℂ)) (funext fun i => ?_))
        have h₁ := congrFun hvw (Sum.inl i)
        have h₂ := congrFun hvw (Sum.inr i)
        simp [LinearEquiv.sumArrowLequivProdArrow] at h₁ h₂ ⊢
        linear_combination (1 / 2 : ℂ) * h₁ + (1 / 2 : ℂ) * h₂
      continuous := by
        have h₁ := j₀.continuous
        have h₂ : Continuous fun p : TotalSpace ℂ E.bundle.E =>
            j₀.map p.proj (η.toFun p.proj p.snd) := j₀.continuous.comp η.continuous_toFun
        refine continuous_pi fun i => ?_
        rcases i with i | i <;> simp [LinearEquiv.sumArrowLequivProdArrow]
        · exact ((continuous_apply i).comp h₁).add ((continuous_apply i).comp h₂)
        · exact ((continuous_apply i).comp h₁).sub ((continuous_apply i).comp h₂) }
  let d : Fin k ⊕ Fin k → ℤˣ := Sum.elim (fun _ => 1) fun _ => -1
  have hd : ∀ x (v : E.bundle.E x) i, j.map x (η.toFun x v) i = sgn (d i) * j.map x v i := by
    intro x v i
    rcases i with i | i <;> simp [j, d, LinearEquiv.sumArrowLequivProdArrow, η.toFun_toFun]
    ring
  refine ⟨_, inferInstance, inferInstance, inducedFrame τ _, inducedSign τ _ d,
    inducedEmbedding E j, isHermitian_inducedSign τ _ d, inducedSign_mul_self τ _ d,
    isOdd_inducedSign τ _ d, inducedEmbedding_equivariant E j,
    inducedEmbedding_gradation E j η d hd, ⟨(inducedEmbedding E j).continuous_proj, fun g x => ?_⟩,
    fun x => ?_⟩
  · exact projTo_intertwine ((inducedFrame τ _).unitary g x) _ _ _
      (E.op g rfl) (op_bijective E g rfl).2 (inducedEmbedding_equivariant E j g rfl)
  · have hG : (inducedSign τ _ d)ᴴ * inducedSign τ _ d = 1 := by
      rw [(isHermitian_inducedSign τ _ d).eq, inducedSign_mul_self]
    exact projTo_intertwine (V := E.bundle.E x) (W := E.bundle.E x) hG false _ _ (η.toFun x)
      (fun v => ⟨η.toFun x v, η.toFun_toFun x v⟩) (inducedEmbedding_gradation E j η d hd x)

end KTheory

end
