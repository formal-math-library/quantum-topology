import Canon.AlgebraicGeometry.Hitchin.SpectralData
import Mathlib.Algebra.GroupWithZero.Action.Prod
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic.Linarith
import Canon.Models.SignCharacterComplex
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

namespace AlgebraicGeometry.Cameral.SpectralDataSanity

open AlgebraicGeometry.Cameral

/-- The Weyl group `{±1}` of `SL₂`. -/
def Wg : Type := ℤˣ

instance : CommGroup Wg := inferInstanceAs (CommGroup ℤˣ)
instance : Fintype Wg := inferInstanceAs (Fintype ℤˣ)
instance : DecidableEq Wg := inferInstanceAs (DecidableEq ℤˣ)

/-- The reflection `s = -1`. -/
def s : Wg := (-1 : ℤˣ)

/-- `{±1}` acts on the lattice `ℤ` by sign. -/
instance : DistribMulAction Wg ℤ where
  smul w n := ((show ℤˣ from w) : ℤ) * n
  one_smul n := one_mul n
  mul_smul a b n := by
    show (((show ℤˣ from a) * (show ℤˣ from b) : ℤˣ) : ℤ) * n = _
    rw [Units.val_mul, mul_assoc]; rfl
  smul_zero _ := mul_zero _
  smul_add _ _ _ := mul_add _ _ _

/-- `{±1}` acts trivially on `ℚ` (degrees). -/
instance : DistribMulAction Wg ℚ where
  smul _ q := q
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

@[simp] lemma smul_rat (w : Wg) (q : ℚ) : w • q = q := rfl
@[simp] lemma one_smul_int (n : ℤ) : (1 : Wg) • n = n := one_mul n
@[simp] lemma s_smul (n : ℤ) : s • n = -n := neg_one_mul n
@[simp] lemma s_inv : s⁻¹ = s := rfl
lemma s_smul_eq (n : ℤ) : s • n = n - AddMonoidHom.id ℤ n • 2 := by
  rw [s_smul, AddMonoidHom.id_apply, smul_eq_mul]; ring
lemma s_smul_eq_two (n : ℤ) : s • n = n - (2 • AddMonoidHom.id ℤ) n • 1 := by
  rw [s_smul, AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, smul_eq_mul, nsmul_eq_mul]
  push_cast; ring
lemma sum_wg {B : Type*} [AddCommMonoid B] (f : Wg → B) : ∑ w, f w = f 1 + f s :=
  Finset.sum_pair (f := f) (show (1 : ℤˣ) ≠ -1 by decide)

/-- Model with `d = id` on degrees `ℚ`, one simple root, coroot `id`, restriction `id`. -/
def datumId : PicardDatum Wg ℤ ℚ ℚ ℚ (fun _ : Unit => ℚ) where
  d := AddMonoidHom.id ℚ
  d_smul _ _ := rfl
  reflection _ := s
  reflection_mul_self _ := by decide
  root _ := 2
  coroot _ := AddMonoidHom.id ℤ
  coroot_root _ := rfl
  reflection_smul _ := s_smul_eq
  restrict _ := AddMonoidHom.id ℚ
  restrict_reflection_smul _ _ := rfl
  const := 0
  d_const _ := rfl
  const_smul _ _ := smul_zero _

/-- Model with `d = 0` on degrees `ℚ`. -/
def datumZero : PicardDatum Wg ℤ ℚ ℚ ℚ (fun _ : Unit => ℚ) :=
  { datumId with d := 0, d_smul := fun _ _ => rfl, d_const := fun _ => rfl }

/-- Model with `d = id` on `ℤ` with the sign action, restriction `0`. -/
def datumSign : PicardDatum Wg ℤ ℤ ℤ ℤ (fun _ : Unit => ℤ) where
  d := AddMonoidHom.id ℤ
  d_smul _ _ := rfl
  reflection _ := s
  reflection_mul_self _ := by decide
  root _ := 2
  coroot _ := AddMonoidHom.id ℤ
  coroot_root _ := rfl
  reflection_smul _ := s_smul_eq
  restrict _ := 0
  restrict_reflection_smul _ _ := rfl
  const := 0
  d_const _ := rfl
  const_smul _ _ := smul_zero _

/-- Model with `d = 0 : ℤ → ℚ`, isomorphisms in `ℤ` with the sign action. -/
def datumTwist : PicardDatum Wg ℤ ℤ ℚ ℤ (fun _ : Unit => ℤ) :=
  { datumSign with d := 0, d_smul := fun _ _ => rfl, d_const := fun _ => rfl }

/-- The line bundle of a point has degree `1`. -/
def pointDeg : Wg →[Wg] ℚ where
  toFun _ := 1
  map_smul' _ _ := rfl

@[simp] lemma pointDeg_apply (x : Wg) : pointDeg x = 1 := rfl

theorem torusTransport_reflection_rat (L : ℤ →+ ℚ) : torusTransport ℚ s L 1 = -L 1 := by
  simp [map_neg]

theorem torusTransport_reflection_int (L : ℤ →+ ℤ) : torusTransport ℤ s L = L := by
  ext; simp

theorem cocharPush_id_one {P : Type*} [AddCommGroup P] (m : P) :
    cocharPush (M := ℤ) (AddMonoidHom.id ℤ) m 1 = m := by
  simp [cocharPush]

theorem pointBundle_degree_zero (μ : ℤ →+ ℤ) (x : Wg) : pointBundle pointDeg μ x = 0 := by
  ext
  simp [pointBundle, cocharPush, sum_wg, map_neg]

theorem pointBundle_invariant {W M P₀ X : Type*} [Group W] [Fintype W] [AddCommGroup M]
    [DistribMulAction W M] [AddCommGroup P₀] [DistribMulAction W P₀] [MulAction W X]
    (O : X →[W] P₀) (μ : M →+ ℤ) (x : X) (w : W) :
    torusTransport P₀ w (pointBundle O μ x) = pointBundle O μ x := by
  simp only [pointBundle, map_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun w' => ?_
  ext χ
  simp only [torusTransport_apply, cocharPush, AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply,
    zmultiplesHom_apply, Equiv.coe_mulLeft, mul_inv_rev, mul_smul, O.map_smul]
  exact smul_comm _ _ _

theorem normPointBundle_bundle {W M P₁ P₀ A ι X : Type*} [Group W] [Fintype W] [AddCommGroup M]
    [DistribMulAction W M] [AddCommGroup P₁] [AddCommGroup P₀] [DistribMulAction W P₁]
    [DistribMulAction W P₀] [AddCommGroup A] {Q : ι → Type*} [∀ i, AddCommGroup (Q i)]
    [MulAction W X] (𝔇 : PicardDatum W M P₁ P₀ A Q) (O : X →[W] P₀) (μ : M →+ ℤ) (x : X) :
    (normPointBundle 𝔇 O μ x).bundle = pointBundle O μ x := by
  refine Finset.sum_congr rfl fun w _ => ?_
  ext χ
  simp only [torusTransport_apply, cocharPush, AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply,
    zmultiplesHom_apply, O.map_smul]
  exact smul_comm _ _ _

theorem torusNorm_sign (F : ℤ →+ ℤ) : (torusNorm datumSign F).bundle = 2 • F := by
  ext
  simp [torusNorm, sum_wg, two_mul]

theorem torusNorm_degree_zero (F : ℤ →+ ℚ) : (torusNorm datumZero F).bundle = 0 := by
  ext
  simp [torusNorm, sum_wg, map_neg]

theorem equivariantSpectralDatum_framing (x : EquivariantSpectralDatum datumId) :
    x.framing () = -2 * x.bundle 1 := by
  have h1 := DFunLike.congr_fun (x.equivariance_hom s) 1
  have h2 := DFunLike.congr_fun (x.compatible ()) 1
  simp [datumId, cocharPush, map_neg] at h1 h2
  linarith

/-- The cocycle `S^w = 0`, `ϖ ≡ id` (invariant since `{±1}` acts on `ℤ →+ ℤ` trivially). -/
def twistedPair : CompatiblePair datumTwist where
  obj _ := 0
  trans _ _ := AddMonoidHom.id ℤ
  trans_hom _ _ := by simp [datumTwist]
  trans_assoc _ _ _ := by ext; simp
  rootIso _ := 0

/-- The lift `(s, 0)` of the reflection in `Aut_S(0)`. -/
def reflectionLift : TwistedAut twistedPair (0 : ℤ →+ ℚ) :=
  ⟨s, 0, by simp [datumTwist, twistedPair]⟩

theorem twistedAut_one_iso : (1 : TwistedAut twistedPair (0 : ℤ →+ ℚ)).iso = AddMonoidHom.id ℤ :=
  rfl

theorem reflectionLift_sq_ne_one : reflectionLift * reflectionLift ≠ 1 := by
  intro h
  have h' := DFunLike.congr_fun (congrArg TwistedAut.iso h) 1
  change (0 + torusTransport ℤ s 0 - AddMonoidHom.id ℤ : ℤ →+ ℤ) 1 = AddMonoidHom.id ℤ 1 at h'
  simp at h'

/-- The zero compatible pair over `datumZero`. -/
def zeroPair : CompatiblePair datumZero where
  obj _ := 0
  trans _ _ := 0
  trans_hom _ _ := by simp
  trans_assoc _ _ _ := by simp
  rootIso _ := 0

/-- `τ : ᴸT(ℂ) → N` for `N = W`: trivial. -/
abbrev τ₁ : Multiplicative (ℤ →+ ℚ) →* Wg := 1

theorem spectralPreDatum_bundle_zero
    {Lα : ∀ i : Unit, Set {n : Wg // MonoidHom.id Wg n = datumZero.reflection i}}
    (x : SpectralPreDatum zeroPair (MonoidHom.id Wg) τ₁ Lα) : x.bundle = 0 := by
  have h := (x.twist s).iso_hom
  rw [x.twist_weyl] at h
  ext
  have h1 := DFunLike.congr_fun h 1
  simp [datumZero, zeroPair, map_neg] at h1
  simp
  linarith

theorem spectralDatum_framing
    (x : SpectralDatum zeroPair (MonoidHom.id Wg) τ₁ fun _ => {⟨s, rfl⟩}) :
    x.framing () ⟨⟨s, rfl⟩, rfl⟩ = -(x.twist s).iso 1 := by
  have h1 := DFunLike.congr_fun (x.compatible () ⟨⟨s, rfl⟩, rfl⟩) 1
  simp [datumZero, datumId, zeroPair, cocharPush] at h1
  exact neg_eq_iff_eq_neg.mp h1.symm

theorem tensorization_trivial :
    tensorization (fun _ : Unit => AddMonoidHom.id ℤ) (1 : ℤ) () 0 (AddMonoidHom.id ℤ) = 1 := by
  simp [tensorization]

theorem tensorization_add {M P₁ A X : Type*} [AddCommGroup M] [AddCommGroup P₁] [AddCommGroup A]
    (fibre : X → P₁ →+ A) (χ χ' : M) (x : X) :
    tensorization fibre (χ + χ') x = tensorization fibre χ x * tensorization fibre χ' x :=
  Equiv.ext fun c => AddMonoidHom.ext fun κ => by simp [tensorization]; abel

section Generic

variable {W M P₁ P₀ A ι X : Type*} [Group W] [AddCommGroup M] [DistribMulAction W M]
  [AddCommGroup P₁] [AddCommGroup P₀] [DistribMulAction W P₁] [DistribMulAction W P₀]
  [AddCommGroup A] {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [MulAction W X]
  {𝔇 : PicardDatum W M P₁ P₀ A Q}

/-- Degenerate: `S^{0,x̃}` (the zero cocharacter) is the trivial datum. -/
theorem normPointBundle_zero_cochar [Fintype W] (O : X →[W] P₀) (x : X) :
    (normPointBundle 𝔇 O (0 : M →+ ℤ) x).bundle = 0 := by
  have h0 : cocharPush (0 : M →+ ℤ) (O x) = 0 := by
    ext; simp [cocharPush]
  simp [normPointBundle, torusNorm, h0]

/-- The equivariant structure of a type-`(𝒪^×, 0)` datum is normalised: `φ_1 = id`. -/
theorem equivariantSpectralDatum_equivariance_one (x : EquivariantSpectralDatum 𝔇) :
    x.equivariance 1 = 0 := by
  have h := x.equivariance_mul 1 1
  rw [mul_one, map_one, AddMonoid.End.one_apply] at h
  simpa using h

/-- A compatible pair at the unit: `d ϖ(1,1) = S^1`. -/
theorem compatiblePair_trans_one_one (S : CompatiblePair 𝔇) : 𝔇.d.comp (S.trans 1 1) = S.obj 1 := by
  have h := S.trans_hom 1 1
  rwa [mul_one, map_one, AddMonoid.End.one_apply, add_left_inj] at h

/-- `ᴸT → Aut_S(L) → W` is a complex: `weylHom ∘ torusHom = 1`. -/
theorem weylHom_comp_torusHom (S : CompatiblePair 𝔇) (L : M →+ P₀) :
    (TwistedAut.weylHom (S := S) (L := L)).comp TwistedAut.torusHom = 1 := by
  ext; rfl

/-- The conjugation formula `g · t · g⁻¹ = w(t)` in `Aut_S(L)`, `w = g.weyl`, `(w t)(χ) = t(w⁻¹χ)`:
`ᴸT → Aut_S(L)` is `W`-equivariant. It uses that the constants are `W`-invariant. -/
theorem torusHom_conj (S : CompatiblePair 𝔇) (L : M →+ P₀) (g : TwistedAut S L) (t : M →+ A) :
    g * TwistedAut.torusHom (Multiplicative.ofAdd t) * g⁻¹ =
      TwistedAut.torusHom (Multiplicative.ofAdd
        (t.comp (DistribSMul.toAddMonoidHom M g.weyl⁻¹))) := by
  have hmul : ∀ a b : TwistedAut S L,
      (a * b).iso = a.iso + torusTransport P₁ a.weyl b.iso - S.trans a.weyl b.weyl :=
    fun _ _ => rfl
  have hmulw : ∀ a b : TwistedAut S L, (a * b).weyl = a.weyl * b.weyl := fun _ _ => rfl
  have hinv : (g⁻¹).iso =
      S.trans g.weyl⁻¹ g.weyl + S.trans 1 1 - torusTransport P₁ g.weyl⁻¹ g.iso := rfl
  have hinvw : (g⁻¹).weyl = g.weyl⁻¹ := rfl
  have hiso : ∀ u, (TwistedAut.torusHom u : TwistedAut S L).iso =
      S.trans 1 1 + 𝔇.const.comp (Multiplicative.toAdd u) := fun _ => rfl
  have hwe : ∀ u, (TwistedAut.torusHom u : TwistedAut S L).weyl = 1 := fun _ => rfl
  have h1 := S.trans_assoc g.weyl 1 1
  have h2 := S.trans_assoc g.weyl g.weyl⁻¹ g.weyl
  have h3 := S.trans_assoc 1 1 g.weyl
  simp only [mul_one, one_mul, mul_inv_cancel, inv_mul_cancel, map_one,
    AddMonoid.End.one_apply] at h1 h2 h3
  have e1 : S.trans g.weyl 1 = torusTransport P₁ g.weyl (S.trans 1 1) := add_right_cancel h1
  have e2 : torusTransport P₁ g.weyl (S.trans g.weyl⁻¹ g.weyl) =
      S.trans g.weyl g.weyl⁻¹ + S.trans 1 g.weyl - S.trans g.weyl 1 := eq_sub_of_add_eq h2.symm
  have e3 : S.trans 1 g.weyl = S.trans 1 1 := (add_right_cancel h3).symm
  have hc : torusTransport P₁ g.weyl (𝔇.const.comp t) =
      𝔇.const.comp (t.comp (DistribSMul.toAddMonoidHom M g.weyl⁻¹)) := by
    ext χ
    simp only [torusTransport_apply, AddMonoidHom.comp_apply,
      DistribSMul.toAddMonoidHom_apply]
    exact 𝔇.const_smul _ _
  have hT : torusTransport P₁ g.weyl (torusTransport P₁ g.weyl⁻¹ g.iso) = g.iso := by
    ext χ; simp only [torusTransport_apply, inv_inv, smul_inv_smul]
  refine TwistedAut.ext (by rw [hmulw, hmulw, hwe, hinvw, mul_one, mul_inv_cancel]; rfl) ?_
  rw [hmul, hmul, hmulw, hwe, hinvw, hinv, hiso, hiso, mul_one, toAdd_ofAdd, toAdd_ofAdd]
  simp only [map_add, map_sub, hc, hT, e2, e1, e3]
  abel

variable {N : Type*} [Group N] {R : CompatiblePair 𝔇} {ν : N →* W}
  {τ : Multiplicative (M →+ A) →* N} {Lα : ∀ i, Set {n : N // ν n = 𝔇.reflection i}}

/-- The twist restricts to the inclusion of `ᴸT`, so `ν ∘ τ = 1`. -/
theorem spectralPreDatum_nu_tau (x : SpectralPreDatum R ν τ Lα) (t : Multiplicative (M →+ A)) :
    ν (τ t) = 1 := by
  rw [← x.twist_weyl, x.twist_torus]; rfl

/-- Degenerate: with no elements over the reflections, `[C]` is vacuous. -/
theorem compatible_empty (x : SpectralPreDatum R ν τ fun _ => ∅) : x.Compatible :=
  fun _ n => n.2.elim

/-- `[C]` is a condition on the `T^α`-torsor `L^α`, not on its points: if it holds at `n`, it
holds at `n' = τ(α^∨ c)·n`, since `i(n') = i(n) + c` and `b(n') = b(n) - c`. -/
theorem compatible_torsor (x : SpectralPreDatum R ν τ Lα) (i : ι) (c : A) (n n' : Lα i)
    (h : n'.1.1 = τ (Multiplicative.ofAdd (cocharPush (𝔇.coroot i) c)) * n.1.1)
    (hn : (𝔇.restrict i).comp (x.twist n.1.1).iso + R.rootIso i =
      -cocharPush (𝔇.coroot i) (x.framing i n)) :
    (𝔇.restrict i).comp (x.twist n'.1.1).iso + R.rootIso i =
      -cocharPush (𝔇.coroot i) (x.framing i n') := by
  have hT : R.trans 1 1 = R.trans 1 (ν n.1.1) := by
    have h' := R.trans_assoc 1 1 (ν n.1.1)
    rw [one_mul, one_mul, map_one, AddMonoid.End.one_apply] at h'
    exact add_right_cancel h'
  have hiso : (x.twist n'.1.1).iso =
      (x.twist n.1.1).iso + 𝔇.const.comp (cocharPush (𝔇.coroot i) c) := by
    rw [h, map_mul, x.twist_torus]
    show R.trans 1 1 + 𝔇.const.comp (cocharPush (𝔇.coroot i) c) +
      torusTransport P₁ 1 (x.twist n.1.1).iso - R.trans 1 (x.twist n.1.1).weyl = _
    rw [x.twist_weyl, ← hT, map_one, AddMonoid.End.one_apply]
    abel
  have hc : (𝔇.restrict i).comp (𝔇.const.comp (cocharPush (𝔇.coroot i) c)) =
      cocharPush (𝔇.coroot i) (𝔇.restrict i (𝔇.const c)) := by
    ext χ
    simp only [cocharPush, AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, zmultiplesHom_apply,
      map_zsmul]
  rw [hiso, AddMonoidHom.comp_add, hc, x.framing_torsor i c n n' h, map_sub, add_right_comm, hn]
  abel

/-- The action of type-`(𝒪^×, 0)` data on spectral data for `(𝒮, S)`:
`(L, i, b) ⊗ (E, φ, c) = (L + E, n ↦ (ν n, i(n) + φ_{ν n}), b + c)` again satisfies `[C]`. -/
theorem spectralDatum_tensor (x : SpectralDatum R ν τ Lα) (e : EquivariantSpectralDatum 𝔇) :
    ∃ y : SpectralDatum R ν τ Lα, y.bundle = x.bundle + e.bundle ∧
      ∀ i n, y.framing i n = x.framing i n + e.framing i := by
  have hφ1 := equivariantSpectralDatum_equivariance_one e
  let f : N → TwistedAut R (x.bundle + e.bundle) := fun n =>
    ⟨ν n, (x.twist n).iso + e.equivariance (ν n), by
      have h := (x.twist n).iso_hom
      rw [x.twist_weyl] at h
      rw [AddMonoidHom.comp_add, map_add, add_add_add_comm, h, e.equivariance_hom]
      abel⟩
  have hf : ∀ n, f n = ⟨ν n, (x.twist n).iso + e.equivariance (ν n), (f n).iso_hom⟩ :=
    fun _ => rfl
  let tw : N →* TwistedAut R (x.bundle + e.bundle) :=
    { toFun := f
      map_one' := TwistedAut.ext (map_one ν) (by
        show (x.twist 1).iso + e.equivariance (ν 1) = R.trans 1 1
        rw [map_one, map_one, hφ1, add_zero]; rfl)
      map_mul' := fun a b => TwistedAut.ext (map_mul ν a b) (by
        show (x.twist (a * b)).iso + e.equivariance (ν (a * b)) =
          (x.twist a).iso + e.equivariance (ν a) +
            torusTransport P₁ (ν a) ((x.twist b).iso + e.equivariance (ν b)) -
            R.trans (ν a) (ν b)
        have h : (x.twist (a * b)).iso = (x.twist a).iso +
            torusTransport P₁ (x.twist a).weyl (x.twist b).iso -
            R.trans (x.twist a).weyl (x.twist b).weyl := by rw [map_mul]; rfl
        rw [h, x.twist_weyl, x.twist_weyl, map_mul, e.equivariance_mul, map_add]
        abel) }
  refine ⟨⟨⟨x.bundle + e.bundle, tw, fun _ => rfl, fun t => ?_,
    fun i n => x.framing i n + e.framing i, fun i c n n' h => ?_⟩, ?_⟩, rfl, fun _ _ => rfl⟩
  · refine TwistedAut.ext (spectralPreDatum_nu_tau x.toSpectralPreDatum t) ?_
    show (x.twist (τ t)).iso + e.equivariance (ν (τ t)) = _
    rw [x.twist_torus, spectralPreDatum_nu_tau x.toSpectralPreDatum t, hφ1, add_zero]; rfl
  · rw [map_add, x.framing_torsor i c n n' h, ← map_add]; congr 1; abel
  · intro i n
    show (𝔇.restrict i).comp ((x.twist n.1.1).iso + e.equivariance (ν n.1.1)) + R.rootIso i =
      -cocharPush (𝔇.coroot i) (x.framing i n + e.framing i)
    rw [AddMonoidHom.comp_add, n.1.2, map_add, neg_add, ← x.compatible i n, ← e.compatible i]
    abel

end Generic

theorem normPointBundle_degree_zero (μ : ℤ →+ ℤ) (x : Wg) :
    (normPointBundle datumZero pointDeg μ x).bundle = 0 := by
  rw [normPointBundle_bundle]; exact pointBundle_degree_zero μ x

/-- Non-instance: when `d = 0`, no equivariant datum has a bundle moved by `s`. -/
theorem equivariantSpectralDatum_datumZero_bundle (x : EquivariantSpectralDatum datumZero) :
    x.bundle = 0 := by
  have h := DFunLike.congr_fun (x.equivariance_hom s) 1
  simp [datumZero, map_neg] at h
  ext
  simp
  linarith

/-- Degenerate: when `d = 0`, every compatible pair has `S^1 = 0`. -/
theorem compatiblePair_obj_one_datumZero (S : CompatiblePair datumZero) : S.obj 1 = 0 := by
  rw [← compatiblePair_trans_one_one]; exact AddMonoidHom.zero_comp _

/-- Degenerate: with no constants, `ᴸT → Aut_S(L)` is trivial. -/
theorem torusHom_datumTwist (t : Multiplicative (ℤ →+ ℤ)) :
    (TwistedAut.torusHom t : TwistedAut twistedPair (0 : ℤ →+ ℚ)) = 1 :=
  TwistedAut.ext rfl (by
    show twistedPair.trans 1 1 + (0 : ℤ →+ ℤ).comp (Multiplicative.toAdd t) = twistedPair.trans 1 1
    rw [AddMonoidHom.zero_comp, add_zero])

theorem weylHom_reflectionLift : TwistedAut.weylHom reflectionLift = s := rfl

/-- A model with constants in which every bundle is isomorphic to the trivial one (`d = snd` is
onto) and `W` acts trivially on `P₁` and `P₀` (`d_smul`, `const_smul` are `rfl`); not a degree
model of a compact curve: `d = snd : ℚ × ℚ → ℚ`, `const = inl` (`A = ℚ` stands for `ℂ^×`),
restriction `fst`, reflection `s`, coroot `α^∨ = id`. -/
def datumDeg : PicardDatum Wg ℤ (ℚ × ℚ) ℚ ℚ (fun _ : Unit => ℚ) where
  d := AddMonoidHom.snd ℚ ℚ
  d_smul _ _ := rfl
  reflection _ := s
  reflection_mul_self _ := by decide
  root _ := 2
  coroot _ := AddMonoidHom.id ℤ
  coroot_root _ := rfl
  reflection_smul _ := s_smul_eq
  restrict _ := AddMonoidHom.fst ℚ ℚ
  restrict_reflection_smul _ _ := rfl
  const := AddMonoidHom.inl ℚ ℚ
  d_const _ := rfl
  const_smul _ _ := rfl

/-- The half-degree `ρ : χ ↦ χ / 2`. -/
def halfDeg : ℤ →+ ℚ := cocharPush (AddMonoidHom.id ℤ) (1 / 2)

@[simp] lemma halfDeg_apply (n : ℤ) : halfDeg n = n / 2 := by
  simp [halfDeg, cocharPush, div_eq_mul_inv]

@[simp] lemma smul_prod (w : Wg) (x : ℚ × ℚ) : w • x = x := rfl

/-- The ramification cocycle as a coboundary, `R^w = ρ - w ⋆ ρ` (`R^1 = 0`, `R^s = χ ↦ χ`),
`ϖ ≡ 0`, root isomorphism `χ ↦ χ`. -/
def coboundaryPair : CompatiblePair datumDeg where
  obj w := halfDeg - torusTransport ℚ w halfDeg
  trans _ _ := 0
  trans_hom w w' := by
    rw [AddMonoidHom.comp_zero, zero_add, map_mul, map_sub, AddMonoid.End.coe_mul,
      Function.comp_apply]
    abel
  trans_assoc _ _ _ := by simp
  rootIso _ := cocharPush (AddMonoidHom.id ℤ) 1

/-- The diagonal `χ ↦ (χ, χ)`. -/
def diagDeg : ℤ →+ ℚ × ℚ := (Int.castAddHom ℚ).prod (Int.castAddHom ℚ)

/-- The `W`-equivariant bundle `χ ↦ χ` with `φ_w = Ĝ - w ⋆ Ĝ` (`Ĝ = diagDeg`), framing `-2`.
A coboundary: isomorphic by `-diagDeg` to the zero datum (not proved here; over `datumDeg`
every datum is of this kind). -/
def equivariantDeg : EquivariantSpectralDatum datumDeg where
  bundle := Int.castAddHom ℚ
  equivariance w := diagDeg - torusTransport (ℚ × ℚ) w diagDeg
  equivariance_hom w := by
    ext; simp [datumDeg, diagDeg]
  equivariance_mul w w' := by
    rw [map_mul, map_sub, AddMonoid.End.coe_mul, Function.comp_apply]
    abel
  framing _ := -2
  compatible _ := by
    ext
    simp [datumDeg, diagDeg, cocharPush]
    norm_num

/-- `W` acting on `ᴸT = Hom(M, A)` by `(w t)(χ) = t(w⁻¹χ)`. -/
def torusWeylAction : Wg →* MulAut (Multiplicative (ℤ →+ ℚ)) where
  toFun w := AddEquiv.toMultiplicative
    { toFun := torusTransport ℚ w
      invFun := torusTransport ℚ w⁻¹
      left_inv := fun t => by ext; simp
      right_inv := fun t => by ext; simp
      map_add' := map_add _ }
  map_one' := by ext t; simp [AddEquiv.toMultiplicative]
  map_mul' w w' := by ext t; simp [AddEquiv.toMultiplicative]

/-- The split extension `ᴸT ⋊ W`. -/
abbrev splitNormalizer : Type := Multiplicative (ℤ →+ ℚ) ⋊[torusWeylAction] Wg

/-- The bundle `L = -ρ`, for which `w ⋆ L = L ⊗ R^w`. -/
def halfDegBundle : ℤ →+ ℚ := -halfDeg

/-- The lift `(w, inl ∘ t) ∈ Aut_R(L)` of `(t, w) ∈ ᴸT ⋊ W`. -/
def halfDegTwistFun (n : splitNormalizer) : TwistedAut coboundaryPair halfDegBundle :=
  ⟨n.right, (AddMonoidHom.inl ℚ ℚ).comp (Multiplicative.toAdd n.left), by
    ext; simp [datumDeg, coboundaryPair, halfDegBundle]; abel⟩

/-- The twist `ᴸT ⋊ W → Aut_R(L)`, `(t, w) ↦ (w, t)`. -/
def halfDegTwist : splitNormalizer →* TwistedAut coboundaryPair halfDegBundle where
  toFun := halfDegTwistFun
  map_one' := TwistedAut.ext rfl (by ext <;> rfl)
  map_mul' a b := TwistedAut.ext rfl (by
    show (AddMonoidHom.inl ℚ ℚ).comp
        (Multiplicative.toAdd (a.left * torusWeylAction a.right b.left)) =
      (AddMonoidHom.inl ℚ ℚ).comp (Multiplicative.toAdd a.left) + torusTransport (ℚ × ℚ) a.right
        ((AddMonoidHom.inl ℚ ℚ).comp (Multiplicative.toAdd b.left)) - 0
    ext <;> simp [torusWeylAction, AddEquiv.toMultiplicative])

@[simp] lemma halfDegTwist_iso (n : splitNormalizer) :
    (halfDegTwist n).iso = (AddMonoidHom.inl ℚ ℚ).comp (Multiplicative.toAdd n.left) := rfl

/-- The lift `(s, t)` of the reflection in `Aut_R(-ρ)`, `t = χ ↦ χ` a constant
`s ⋆ L ≅ L ⊗ R^s`. Over `coboundaryPair` (`ϖ ≡ 0`, `N` split) this is an untwisted automorphism
of the trivial pair shifted by `ρ` (not proved here). -/
def reflectionLiftDeg : TwistedAut coboundaryPair halfDegBundle :=
  halfDegTwist ⟨Multiplicative.ofAdd (Int.castAddHom ℚ), s⟩

/-- The source's `L_α = N(T^α) - T^α`: every element of `ᴸT ⋊ W` over `s` (here `T^α = ᴸT`,
since `α^∨ = id` on `M = ℤ`). -/
def fullCoset : ∀ i : Unit, Set {n : splitNormalizer //
    SemidirectProduct.rightHom (φ := torusWeylAction) n = datumDeg.reflection i} :=
  fun _ => Set.univ

/-- The canonical lift `L_α = {(0, s)}` of `s_α`, over `s_α`. -/
def canonicalLift : ∀ i : Unit, Set {n : splitNormalizer //
    SemidirectProduct.rightHom (φ := torusWeylAction) n = datumDeg.reflection i} :=
  fun _ => {⟨SemidirectProduct.inr s, rfl⟩}

/-- The triple `(L, i, b)` over `R`: `L = -ρ`, the twist `(t, w) ↦ (w, t)`, framing
`b((t, s)) = b - t(1)` on any `L_α` (`b` at the canonical lift `(0, s)`). -/
def coboundaryPreDatumOf (b : ℚ) (Lα : ∀ i : Unit, Set {n : splitNormalizer //
    SemidirectProduct.rightHom (φ := torusWeylAction) n = datumDeg.reflection i}) :
    SpectralPreDatum coboundaryPair (SemidirectProduct.rightHom (φ := torusWeylAction))
      (SemidirectProduct.inl (φ := torusWeylAction)) Lα where
  bundle := halfDegBundle
  twist := halfDegTwist
  twist_weyl _ := rfl
  twist_torus t := TwistedAut.ext rfl (by
    show (AddMonoidHom.inl ℚ ℚ).comp (Multiplicative.toAdd (SemidirectProduct.inl t).left) =
      0 + (AddMonoidHom.inl ℚ ℚ).comp (Multiplicative.toAdd t)
    rw [SemidirectProduct.left_inl, zero_add])
  framing _ n := b - Multiplicative.toAdd n.1.1.left 1
  framing_torsor _ c n n' h := by
    rw [h]
    simp [datumDeg, cocharPush]
    abel

/-- The triple `(L, i, b)` on the source's `L_α`, with framing `-1` at `(0, s)` (`A = ℚ` stands
for `ℂ^×`). -/
def coboundaryPreDatum := coboundaryPreDatumOf (-1) fullCoset

/-- `[C]` holds for the framing `-1` at `(0, s)` at every element over `s`, for any `L_α`. -/
theorem coboundaryDatum_compatible (Lα : ∀ i : Unit, Set {n : splitNormalizer //
    SemidirectProduct.rightHom (φ := torusWeylAction) n = datumDeg.reflection i}) :
    (coboundaryPreDatumOf (-1) Lα).Compatible := by
  intro _ n
  erw [halfDegTwist_iso]
  ext
  simp [coboundaryPreDatumOf, coboundaryPair, datumDeg, cocharPush]

/-- Non-instance: with framing `0` at `(0, s)`, `[C]` fails for the canonical lift. -/
theorem coboundaryDatum_not_compatible :
    ¬ (coboundaryPreDatumOf 0 canonicalLift).Compatible := by
  intro h
  have h1 := DFunLike.congr_fun (h () ⟨_, rfl⟩) 1
  erw [halfDegTwist_iso] at h1
  simp [coboundaryPreDatumOf, coboundaryPair, datumDeg, cocharPush] at h1

/-- The spectral datum on the source's `L_α` (every element over `s`), with framing `-1` at
`(0, s)`. -/
def coboundaryDatum : SpectralDatum coboundaryPair
    (SemidirectProduct.rightHom (φ := torusWeylAction))
    (SemidirectProduct.inl (φ := torusWeylAction)) fullCoset where
  toSpectralPreDatum := coboundaryPreDatum
  compatible := coboundaryDatum_compatible fullCoset

/-- Spectral data exist at the source's `L_α = N(T^α) - T^α` (every element of `ᴸT ⋊ W` over
`s`), in the `SL₂` model. -/
theorem nonempty_spectralDatum_fullCoset :
    Nonempty (SpectralDatum coboundaryPair (SemidirectProduct.rightHom (φ := torusWeylAction))
      (SemidirectProduct.inl (φ := torusWeylAction)) fullCoset) :=
  ⟨coboundaryDatum⟩

/-- `[C]` at the one point `(0, s)` of `L^α` implies `[C]` on the whole coset, in the `SL₂`
model: every element over `s` is `τ(α^∨ c)·(0, s)`. -/
theorem compatible_fullCoset_of_canonicalLift
    (x : SpectralPreDatum coboundaryPair (SemidirectProduct.rightHom (φ := torusWeylAction))
      (SemidirectProduct.inl (φ := torusWeylAction)) fullCoset)
    (h : (datumDeg.restrict ()).comp (x.twist (SemidirectProduct.inr s)).iso +
        coboundaryPair.rootIso () =
      -cocharPush (datumDeg.coroot ()) (x.framing () ⟨⟨SemidirectProduct.inr s, rfl⟩, trivial⟩)) :
    x.Compatible := by
  rintro ⟨⟩ n
  refine compatible_torsor x () (Multiplicative.toAdd n.1.1.left 1)
    ⟨⟨SemidirectProduct.inr s, rfl⟩, trivial⟩ n ?_ h
  have hr : n.1.1.right = s := n.1.2
  refine SemidirectProduct.ext ?_ ?_
  · simp only [SemidirectProduct.mul_left, SemidirectProduct.left_inl,
      SemidirectProduct.right_inl, map_one, SemidirectProduct.left_inr,
      mul_one]
    refine Multiplicative.toAdd.injective (AddMonoidHom.ext_int ?_)
    simp [datumDeg, cocharPush]
  · simp [hr]

theorem reflectionLiftDeg_iso_ne_zero : reflectionLiftDeg.iso ≠ 0 := fun h => by
  rw [reflectionLiftDeg, halfDegTwist_iso] at h
  simpa using congrArg Prod.fst (DFunLike.congr_fun h 1)

/-- `ᴸT → Aut_R(L)` is injective in the model with constants. -/
theorem torusHom_injective :
    Function.Injective (TwistedAut.torusHom :
      Multiplicative (ℤ →+ ℚ) →* TwistedAut coboundaryPair halfDegBundle) := by
  intro t t' h
  have h1 := add_left_cancel (congrArg TwistedAut.iso h)
  refine Multiplicative.toAdd.injective (AddMonoidHom.ext fun χ => ?_)
  simpa [datumDeg] using congrArg Prod.fst (DFunLike.congr_fun h1 χ)

/-- Non-instance: with constants, a twist cannot send `ᴸT` to `1`: no pre-datum has `τ = 1`. -/
theorem isEmpty_spectralPreDatum_tau_one
    (Lα : ∀ i : Unit, Set {n : Wg // MonoidHom.id Wg n = datumDeg.reflection i}) :
    IsEmpty (SpectralPreDatum coboundaryPair (MonoidHom.id Wg)
      (1 : Multiplicative (ℤ →+ ℚ) →* Wg) Lα) := by
  refine ⟨fun x => ?_⟩
  have h := x.twist_torus (Multiplicative.ofAdd (Int.castAddHom ℚ))
  rw [MonoidHom.one_apply, map_one] at h
  have h1 := congrArg Prod.fst (DFunLike.congr_fun (congrArg TwistedAut.iso h) 1)
  change (0 : ℚ) = 0 + (1 : ℚ) at h1
  norm_num at h1

section RootPairSL2

open Canon.Models.SignCharacterComplex

/-- `{±1}` acts trivially on the constants `ℂ^×` (constant functions are invariant under the deck
transformation `z ↦ -z`). -/
scoped instance wgActionConstants : DistribMulAction Wg (Additive ℂˣ) where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- The elements of `{±1}` are `1` and the reflection `s`. -/
theorem wg_cases (w : Wg) : w = 1 ∨ w = s := Int.units_eq_one_or w

/-- The reflection is not the unit. -/
theorem s_ne_one : s ≠ 1 := by decide

/-- The reflection is an involution. -/
theorem s_mul_s : s * s = 1 := by decide

/-- The reflection acts on degrees `ℤ →+ ℚ` of `ᴸT`-bundles by `L ↦ -L`. -/
theorem torusTransport_s_rat (L : ℤ →+ ℚ) : torusTransport ℚ s L = -L := by
  ext; simp [map_neg]

/-- The class `α^∨(-1) = (χ ↦ (-1)^χ)` is fixed by `W`. -/
theorem torusTransport_signChar (w : Wg) :
    torusTransport (Additive ℂˣ) w signChar = signChar := by
  refine AddMonoidHom.ext fun χ => ?_
  rcases wg_cases w with rfl | rfl
  · show signChar ((1 : Wg)⁻¹ • χ) = signChar χ
    rw [inv_one, one_smul_int]
  · show signChar (s⁻¹ • χ) = signChar χ
    rw [s_inv, s_smul, signChar_neg]

/-- Line bundles on `ℙ¹` in the degree model: `d = 0 : ℂ^× → ℚ` (degrees `ℤ ⊂ ℚ`), constants
`ℂ^×`, restriction
of a constant to the two points of `D^α = 0 + ∞` the diagonal, reflection `s`, coroot
`α^∨ = id` (`ᴸG = SL₂`). -/
def datumProjLine : PicardDatum Wg ℤ (Additive ℂˣ) ℚ (Additive ℂˣ)
    (fun _ : Unit => Additive ℂˣ × Additive ℂˣ) where
  d := 0
  d_smul _ _ := rfl
  reflection _ := s
  reflection_mul_self _ := by decide
  root _ := 2
  coroot _ := AddMonoidHom.id ℤ
  coroot_root _ := rfl
  reflection_smul _ := s_smul_eq
  restrict _ := (AddMonoidHom.id _).prod (AddMonoidHom.id _)
  restrict_reflection_smul _ _ := rfl
  const := AddMonoidHom.id _
  d_const _ := rfl
  const_smul _ _ := rfl

/-- The degrees of the root cocycle: `R^1 = 0`, `R^s = α^∨(𝒪(D^α))`, `χ ↦ 2χ`. -/
def rootObj (w : Wg) : ℤ →+ ℚ := if w = s then 2 • Int.castAddHom ℚ else 0

/-- The isomorphisms `ϖ(w, w') : R^{ww'} ≅ R^w ⊗ w ⋆ R^{w'}`: `ϖ(s, s) = α^∨(-1)`, else `1`. -/
def rootTrans (a b : Wg) : ℤ →+ Additive ℂˣ := if a = s ∧ b = s then signChar else 0

/-- A model of the root pair `(R, R)` of `ᴸG = SL₂` on the cameral cover `z ↦ z²` of `ℙ¹`: `R^s`
of degree `χ ↦ 2χ`, `ϖ(s, s) = α^∨(-1)`, `rootIso = 0`. The source treats the root pair in general
(§A.1.4, p. 70) and prints neither this cover nor a formula for `ϖ`; here `ϖ` is the class of the
non-split extension `N(ᴸT)`. -/
def rootPairSL2 : CompatiblePair datumProjLine where
  obj := rootObj
  trans := rootTrans
  trans_hom w w' := by
    rw [show datumProjLine.d = 0 from rfl, AddMonoidHom.zero_comp, zero_add]
    rcases wg_cases w with rfl | rfl <;> rcases wg_cases w' with rfl | rfl <;>
      simp [rootObj, s_mul_s, s_ne_one.symm, torusTransport_s_rat]
  trans_assoc a b c := by
    rcases wg_cases a with rfl | rfl <;> rcases wg_cases b with rfl | rfl <;>
      rcases wg_cases c with rfl | rfl <;>
      simp [rootTrans, s_mul_s, s_ne_one.symm, torusTransport_signChar]
  rootIso _ := 0

/-- The bundle `L = 𝒪(-1)` on `C̃`, of degree `χ ↦ -χ`: `s ⋆ L = L ⊗ R^s`. -/
def rootBundle : ℤ →+ ℚ := -Int.castAddHom ℚ

/-- The lift `(s, i) ∈ Aut_R(L)` of the reflection, for any `i : s ⋆ L ≅ L ⊗ R^s`. -/
def rootLift (i : ℤ →+ Additive ℂˣ) : TwistedAut rootPairSL2 rootBundle :=
  ⟨s, i, by
    refine AddMonoidHom.ext fun χ => ?_
    show (0 : ℚ) + s • rootBundle (s⁻¹ • χ) = rootBundle χ + rootObj s χ
    simp [rootBundle, rootObj]
    ring⟩

/-- `R^s ≠ 0`: the pair is not the trivial pair `(𝒪^×, 0)`. -/
theorem rootPairSL2_obj_s_ne_zero : rootPairSL2.obj s ≠ 0 := fun h => by
  have h1 := DFunLike.congr_fun h 1
  simp [rootPairSL2, rootObj] at h1

/-- At the degenerate competitor `coboundaryPair` every `R^w` is isomorphic to the trivial bundle
(`d = snd` is onto). This holds of every pair over `datumDeg`; that the pair is isomorphic to the
trivial pair (trivialisations respecting `ϖ`) is not proved here. -/
theorem coboundaryPair_obj_trivial (w : Wg) :
    ∃ f : ℤ →+ ℚ × ℚ, datumDeg.d.comp f = coboundaryPair.obj w :=
  ⟨(AddMonoidHom.inr ℚ ℚ).comp (coboundaryPair.obj w), AddMonoidHom.ext fun _ => rfl⟩

/-- At the root pair `R^s = α^∨(𝒪(D^α))` is not isomorphic to the trivial bundle (its degree is
`χ ↦ 2χ`, and isomorphisms preserve degree). -/
theorem rootPairSL2_obj_s_not_trivial :
    ¬ ∃ f : ℤ →+ Additive ℂˣ, datumProjLine.d.comp f = rootPairSL2.obj s := by
  rintro ⟨f, hf⟩
  exact rootPairSL2_obj_s_ne_zero (hf.symm.trans (AddMonoidHom.zero_comp f))

/-- `ϖ` is not a coboundary: no change of the isomorphisms `ϖ` by constants makes it trivial. -/
theorem rootPairSL2_trans_not_coboundary :
    ¬ ∃ f : Wg → ℤ →+ Additive ℂˣ, ∀ a b,
      rootPairSL2.trans a b = f a + torusTransport (Additive ℂˣ) a (f b) - f (a * b) := by
  rintro ⟨f, hf⟩
  have h1 := hf 1 1
  have h2 := DFunLike.congr_fun (hf s s) 1
  simp only [rootPairSL2, rootTrans, s_ne_one.symm, false_and, if_false, mul_one, map_one,
    AddMonoid.End.one_apply] at h1
  have h1' : f 1 = 0 := calc f 1 = f 1 + f 1 - f 1 := by abel
    _ = 0 := h1.symm
  simp only [rootPairSL2, rootTrans, and_self, if_true, s_mul_s, h1'] at h2
  have h3 : torusTransport (Additive ℂˣ) s (f s) 1 = f s (-1) := by
    show s • f s (s⁻¹ • 1) = _
    rw [s_inv, s_smul]; rfl
  change signChar 1 = f s 1 + torusTransport (Additive ℂˣ) s (f s) 1 - 0 at h2
  rw [h3, sub_zero, ← map_add, add_neg_cancel, map_zero] at h2
  exact signChar_one_ne_zero h2

/-- `Aut_R(L) → W` is onto at `L = 𝒪(-1)`. Not printed by the source: its complex (A.1) has no
`→ 0` on the right, and exactness of the three-term complex (A.1) is exactness at `Aut_R(L)`.
It holds for this `L` only. -/
theorem rootPairSL2_weylHom_surjective :
    Function.Surjective (TwistedAut.weylHom : TwistedAut rootPairSL2 rootBundle →* Wg) := by
  intro w
  rcases wg_cases w with rfl | rfl
  · exact ⟨1, rfl⟩
  · exact ⟨rootLift 0, rfl⟩

/-- The complex `ᴸT → Aut_R(L) → W` (§A.1.2, p. 69) is exact in the middle: the kernel of
`Aut_R(L) → W` is the image of `ᴸT`. In this model every isomorphism is a constant, so it holds
for every pair and bundle over `datumProjLine`. -/
theorem rootPairSL2_exact (g : TwistedAut rootPairSL2 rootBundle) (hg : g.weyl = 1) :
    ∃ t, TwistedAut.torusHom t = g := by
  refine ⟨Multiplicative.ofAdd g.iso, TwistedAut.ext hg.symm ?_⟩
  show rootTrans 1 1 + (AddMonoidHom.id _).comp g.iso = g.iso
  simp only [rootTrans, s_ne_one.symm, false_and, if_false, AddMonoidHom.id_comp]
  exact zero_add g.iso

/-- Every lift `n` of the reflection squares to `α^∨(-1)`, as in the normaliser of the torus of
`SL₂` (`n² = -1`). -/
theorem rootPairSL2_sq (g : TwistedAut rootPairSL2 rootBundle) (hg : g.weyl = s) :
    g * g = TwistedAut.torusHom (Multiplicative.ofAdd signChar) := by
  refine TwistedAut.ext (by show g.weyl * g.weyl = 1; rw [hg, s_mul_s]) ?_
  show g.iso + torusTransport (Additive ℂˣ) g.weyl g.iso - rootTrans g.weyl g.weyl =
    rootTrans 1 1 + (AddMonoidHom.id _).comp signChar
  rw [hg]
  refine AddMonoidHom.ext fun χ => ?_
  have h : torusTransport (Additive ℂˣ) s g.iso χ = g.iso (-χ) := by
    show s • g.iso (s⁻¹ • χ) = _
    rw [s_inv, s_smul]; rfl
  rw [AddMonoidHom.sub_apply, AddMonoidHom.add_apply, h, ← map_add, add_neg_cancel, map_zero,
    zero_sub, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
  simp only [rootTrans, and_self, if_true, s_ne_one.symm, if_false,
    AddMonoidHom.zero_apply, zero_add]
  rw [neg_eq_iff_add_eq_zero]
  exact signChar_add_self χ

/-- Separation from the degenerate pair: at `rootPairSL2` no lift of the reflection has order `2`
(the extension `ᴸT → Aut_R(L) → W` does not split). -/
theorem rootPairSL2_lift_sq_ne_one (g : TwistedAut rootPairSL2 rootBundle) (hg : g.weyl = s) :
    g * g ≠ 1 := fun h => by
  rw [rootPairSL2_sq g hg] at h
  have h1 := DFunLike.congr_fun (congrArg TwistedAut.iso h) 1
  change rootTrans 1 1 1 + signChar 1 = rootTrans 1 1 1 at h1
  exact signChar_one_ne_zero (add_eq_left.mp h1)

/-- At `coboundaryPair` (`ϖ ≡ 0`, every `R^w` trivial) the image of `(0, s)` under `halfDegTwist`
has order `2`. This holds of any homomorphism out of `splitNormalizer`; the statement about
`Aut_R(L)` itself is `coboundaryPair_exists_lift_sq_one`. -/
theorem coboundaryPair_lift_sq_one :
    halfDegTwist (SemidirectProduct.inr s) * halfDegTwist (SemidirectProduct.inr s) = 1 := by
  rw [← map_mul, ← map_mul, s_mul_s, map_one, map_one]

/-- At the degenerate competitor `coboundaryPair` (`ϖ ≡ 0`) some lift of the reflection in
`Aut_R(L)` has order `2`: the extension `ᴸT → Aut_R(L) → W` splits. -/
theorem coboundaryPair_exists_lift_sq_one :
    ∃ g : TwistedAut coboundaryPair halfDegBundle, g.weyl = s ∧ g * g = 1 :=
  ⟨halfDegTwist (SemidirectProduct.inr s), rfl, coboundaryPair_lift_sq_one⟩

/-- The lift `reflectionLiftDeg` of the reflection has order `2` in `Aut_R(L)` over
`coboundaryPair`. -/
theorem reflectionLiftDeg_sq_one : reflectionLiftDeg * reflectionLiftDeg = 1 := by
  refine TwistedAut.ext (show s * s = 1 from s_mul_s) ?_
  show reflectionLiftDeg.iso + torusTransport (ℚ × ℚ) s reflectionLiftDeg.iso - 0 = 0
  rw [reflectionLiftDeg, halfDegTwist_iso]
  refine AddMonoidHom.ext fun χ => Prod.ext ?_ ?_ <;>
    simp only [toAdd_ofAdd, sub_zero, AddMonoidHom.add_apply, AddMonoidHom.coe_comp,
      Int.coe_castAddHom, Function.comp_apply, AddMonoidHom.inl_apply, torusTransport_apply, s_inv,
      s_smul, Int.cast_neg, Prod.smul_mk, smul_neg, smul_rat, smul_zero, Prod.mk_add_mk,
      add_neg_cancel, add_zero, AddMonoidHom.zero_apply, Prod.fst_zero, Prod.snd_zero]

/-- `ϖ(1, w) = 1`: the cocycle is normalised on the left. -/
theorem rootTrans_one_left (w : Wg) : rootTrans 1 w = 0 := by
  simp [rootTrans, s_ne_one.symm]

/-- Stand-in for `N(ᴸT)` of `SL₂` (the isomorphism with the matrix normaliser is not
proved here): defined as the extension `ᴸT → Aut_R(L) → W` of (A.1) at the root pair:
exact (`rootPairSL2_exact`, `rootPairSL2_weylHom_surjective`) and non-split, every lift `n` of
the reflection having `n² = α^∨(-1)` (`rootPairSL2_sq`). -/
abbrev normalizerSL2 : Type := TwistedAut rootPairSL2 rootBundle

/-- In `N(ᴸT)`, `τ(t) · n` has isomorphism `t + i(n)`. -/
theorem iso_torusHom_mul (t : Multiplicative (ℤ →+ Additive ℂˣ)) (n : normalizerSL2) :
    (TwistedAut.torusHom t * n).iso = Multiplicative.toAdd t + n.iso := by
  show rootTrans 1 1 + (AddMonoidHom.id _).comp (Multiplicative.toAdd t) +
    torusTransport (Additive ℂˣ) 1 n.iso - rootTrans 1 n.weyl = _
  rw [rootTrans_one_left, rootTrans_one_left, map_one, AddMonoid.End.one_apply,
    AddMonoidHom.id_comp]
  abel

/-- The source's `L_α = N(T^α) - T^α`: every element of `N(ᴸT)` over `s` (`G^α = SL₂` itself). -/
def cosetSL2 : ∀ i : Unit,
    Set {n : normalizerSL2 // TwistedAut.weylHom n = datumProjLine.reflection i} :=
  fun _ => Set.univ

/-- A spectral datum for the root pair of `SL₂` on `ℙ¹`: `L = 𝒪(-1)`, the twist the identity of
`N(ᴸT) = Aut_R(L)` (so `twist_weyl` and `twist_torus` are `rfl`), framing `b(n) = -i(n)|_{D^α}`
at `χ = 1`, so that `[C]` holds by construction. -/
def rootSpectralDatum : SpectralDatum rootPairSL2 TwistedAut.weylHom TwistedAut.torusHom
    cosetSL2 where
  bundle := rootBundle
  twist := MonoidHom.id _
  twist_weyl _ := rfl
  twist_torus _ := rfl
  framing i n := -(datumProjLine.restrict i (n.1.1.iso 1))
  framing_torsor i c n n' h := by
    congr 1
    show -(datumProjLine.restrict i (n'.1.1.iso 1)) =
      -(datumProjLine.restrict i (n.1.1.iso 1)) - datumProjLine.restrict i c
    rw [h, iso_torusHom_mul, toAdd_ofAdd]
    change -(datumProjLine.restrict i (cocharPush (AddMonoidHom.id ℤ) c 1 + n.1.1.iso 1)) = _
    rw [cocharPush_id_one, map_add]
    abel
  compatible i n := by
    refine AddMonoidHom.ext_int ?_
    change datumProjLine.restrict i (n.1.1.iso 1) + 0 =
      -(cocharPush (AddMonoidHom.id ℤ) (-(datumProjLine.restrict i (n.1.1.iso 1))) 1)
    rw [cocharPush_id_one, neg_neg, add_zero]

/-- A `W`-equivariant structure `φ_s = (χ ↦ t^χ)` on the trivial bundle, framing `-t` on both
points of `D^α`: a spectral datum of type `(𝒪^×, 0)` over `ℙ¹`. -/
def constEquivariant (t : Additive ℂˣ) : EquivariantSpectralDatum datumProjLine where
  bundle := 0
  equivariance w := if w = s then zmultiplesHom _ t else 0
  equivariance_hom w := by
    rw [show datumProjLine.d = 0 from rfl, AddMonoidHom.zero_comp, map_zero, add_zero]
  equivariance_mul w w' := by
    refine AddMonoidHom.ext_int ?_
    rcases wg_cases w with rfl | rfl <;> rcases wg_cases w' with rfl | rfl <;>
      simp [s_mul_s, s_ne_one.symm]
    change (0 : Additive ℂˣ) = t + -t
    rw [add_neg_cancel]
  framing _ := -datumProjLine.restrict () t
  compatible _ := by
    refine AddMonoidHom.ext_int ?_
    change datumProjLine.restrict () (zmultiplesHom _ t 1) =
      -(cocharPush (AddMonoidHom.id ℤ) (-datumProjLine.restrict () t) 1)
    rw [cocharPush_id_one, neg_neg, zmultiplesHom_apply, one_smul]

/-- The spectral data of type `(𝒪^×, 0)` act on those for a compatible pair (§A.2, p. 72). At the
root pair of `SL₂`, `(L, i, b) ⊗ (E, φ, c)` can move the framing of `rootSpectralDatum` by `-t`. -/
theorem rootSpectralDatum_tensor (t : Additive ℂˣ) :
    ∃ y : SpectralDatum rootPairSL2 TwistedAut.weylHom TwistedAut.torusHom cosetSL2,
      y.bundle = rootBundle ∧ ∀ i n,
        y.framing i n = rootSpectralDatum.framing i n - datumProjLine.restrict () t := by
  obtain ⟨y, hb, hf⟩ := spectralDatum_tensor rootSpectralDatum (constEquivariant t)
  refine ⟨y, hb.trans (add_zero _), fun i n => (hf i n).trans ?_⟩
  show _ + -datumProjLine.restrict () t = _
  rw [sub_eq_add_neg]

end RootPairSL2

section RootPairTorsor

/-- In `Aut_R(L)`, for any bundle `L`, `τ(t) · n` has isomorphism `t + i(n)`. -/
theorem iso_torusHom_mul_of {L : ℤ →+ ℚ} (t : Multiplicative (ℤ →+ Additive ℂˣ))
    (n : TwistedAut rootPairSL2 L) :
    (TwistedAut.torusHom t * n).iso = Multiplicative.toAdd t + n.iso := by
  show rootTrans 1 1 + (AddMonoidHom.id _).comp (Multiplicative.toAdd t) +
    torusTransport (Additive ℂˣ) 1 n.iso - rootTrans 1 n.weyl = _
  rw [rootTrans_one_left, rootTrans_one_left, map_one, AddMonoid.End.one_apply,
    AddMonoidHom.id_comp]
  abel

/-- Every triple `(L, i, b)` over the root pair has `L = 𝒪(-1)`: `s ⋆ L = L ⊗ R^s` forces
`-deg L = deg L + 2`. -/
theorem rootPreDatum_bundle (x : SpectralPreDatum rootPairSL2 TwistedAut.weylHom
    TwistedAut.torusHom cosetSL2) : x.bundle = rootBundle := by
  have h := DFunLike.congr_fun (x.twist (rootLift 0)).iso_hom 1
  rw [x.twist_weyl] at h
  change (0 : ℚ) + s • x.bundle (s⁻¹ • 1) = x.bundle 1 + rootObj s 1 at h
  rw [s_inv, s_smul, map_neg] at h
  simp [rootObj] at h
  refine AddMonoidHom.ext_int ?_
  simp [rootBundle]
  linarith

/-- The chosen lift of `w ∈ W` to `N(ᴸT)`: `1` over `1`, `(s, 1)` over `s`. -/
def rootSection (w : Wg) : normalizerSL2 := if w = s then rootLift 0 else 1

/-- The chosen lift lies over `w`. -/
theorem rootSection_weyl (w : Wg) : (rootSection w).weyl = w := by
  rcases wg_cases w with rfl | rfl
  · simp [rootSection, s_ne_one.symm]; rfl
  · simp [rootSection]; rfl

/-- Every `n ∈ N(ᴸT)` is `τ(t)` times the chosen lift of its image in `W`. -/
theorem eq_torusHom_mul_rootSection (n : normalizerSL2) :
    n = TwistedAut.torusHom (Multiplicative.ofAdd (n.iso - (rootSection n.weyl).iso)) *
      rootSection n.weyl := by
  refine TwistedAut.ext ?_ ?_
  · show n.weyl = 1 * (rootSection n.weyl).weyl
    rw [one_mul, rootSection_weyl]
  · rw [iso_torusHom_mul, toAdd_ofAdd]
    exact (sub_add_cancel _ _).symm

variable (x y : SpectralDatum rootPairSL2 TwistedAut.weylHom TwistedAut.torusHom cosetSL2)

/-- The difference `i_y(n) - i_x(n)` of two twists. -/
def twistDiff (n : normalizerSL2) : ℤ →+ Additive ℂˣ := (y.twist n).iso - (x.twist n).iso

/-- The difference of two twists is a crossed homomorphism over `ν`. -/
theorem twistDiff_mul (a b : normalizerSL2) :
    twistDiff x y (a * b) =
      twistDiff x y a + torusTransport (Additive ℂˣ) a.weyl (twistDiff x y b) := by
  have hy : (y.twist (a * b)).iso = (y.twist a).iso +
      torusTransport (Additive ℂˣ) a.weyl (y.twist b).iso - rootTrans a.weyl b.weyl := by
    rw [map_mul]
    show _ + torusTransport _ (y.twist a).weyl _ - rootTrans (y.twist a).weyl (y.twist b).weyl = _
    rw [y.twist_weyl, y.twist_weyl]; rfl
  have hx : (x.twist (a * b)).iso = (x.twist a).iso +
      torusTransport (Additive ℂˣ) a.weyl (x.twist b).iso - rootTrans a.weyl b.weyl := by
    rw [map_mul]
    show _ + torusTransport _ (x.twist a).weyl _ - rootTrans (x.twist a).weyl (x.twist b).weyl = _
    rw [x.twist_weyl, x.twist_weyl]; rfl
  simp only [twistDiff, hy, hx, map_sub]
  abel

/-- The difference of two twists depends only on the image in `W`. -/
theorem twistDiff_eq (n : normalizerSL2) :
    twistDiff x y n = twistDiff x y (rootSection n.weyl) := by
  conv_lhs => rw [eq_torusHom_mul_rootSection n]
  rw [twistDiff_mul]
  have h0 : ∀ t, twistDiff x y (TwistedAut.torusHom t) = 0 := fun t => by
    unfold twistDiff
    rw [y.twist_torus, x.twist_torus]
    exact sub_self (_ : ℤ →+ Additive ℂˣ)
  rw [h0]
  show 0 + torusTransport (Additive ℂˣ) 1 _ = _
  rw [map_one, AddMonoid.End.one_apply]
  exact zero_add _

/-- The base point `(s, 1)` of `L_α`. -/
def cosetBase : cosetSL2 () := ⟨⟨rootLift 0, rfl⟩, trivial⟩

/-- Every point `n` of `L_α` is `τ(α^∨ c) · (s, 1)` with `c = i(n)(1)`. -/
theorem coset_eq (n : cosetSL2 ()) :
    n.1.1 = TwistedAut.torusHom (Multiplicative.ofAdd
      (cocharPush (datumProjLine.coroot ()) (n.1.1.iso 1))) * cosetBase.1.1 := by
  refine TwistedAut.ext ?_ ?_
  · show n.1.1.weyl = 1 * s
    rw [one_mul]; exact n.1.2
  · rw [iso_torusHom_mul, toAdd_ofAdd]
    refine AddMonoidHom.ext_int ?_
    change n.1.1.iso 1 = cocharPush (AddMonoidHom.id ℤ) (n.1.1.iso 1) 1 + (0 : Additive ℂˣ)
    rw [cocharPush_id_one]; exact (add_zero _).symm

/-- The type-`(𝒪^×, 0)` datum carrying `x` to `y`: the trivial bundle, `φ_w = i_y - i_x` at the
chosen lift of `w`, framing `b_y - b_x` at `(s, 1)`. -/
def rootDiffDatum : EquivariantSpectralDatum datumProjLine where
  bundle := 0
  equivariance w := twistDiff x y (rootSection w)
  equivariance_hom w := by
    rw [show datumProjLine.d = 0 from rfl, AddMonoidHom.zero_comp, map_zero]
    exact zero_add _
  equivariance_mul w w' := by
    have h1 := twistDiff_eq x y (rootSection w * rootSection w')
    have hw : (rootSection w * rootSection w').weyl = w * w' := by
      show (rootSection w).weyl * (rootSection w').weyl = _
      rw [rootSection_weyl, rootSection_weyl]
    rw [hw] at h1
    rw [← h1, twistDiff_mul, rootSection_weyl]
  framing _ := y.framing () cosetBase - x.framing () cosetBase
  compatible i := by
    obtain ⟨⟩ := i
    have hy := DFunLike.congr_fun (y.compatible () cosetBase) 1
    have hx := DFunLike.congr_fun (x.compatible () cosetBase) 1
    change datumProjLine.restrict () ((y.twist (rootLift 0)).iso 1) + 0 =
      -(cocharPush (AddMonoidHom.id ℤ) (y.framing () cosetBase) 1) at hy
    change datumProjLine.restrict () ((x.twist (rootLift 0)).iso 1) + 0 =
      -(cocharPush (AddMonoidHom.id ℤ) (x.framing () cosetBase) 1) at hx
    rw [cocharPush_id_one, add_zero] at hy hx
    refine AddMonoidHom.ext_int ?_
    change datumProjLine.restrict () ((y.twist (rootLift 0)).iso 1 -
      (x.twist (rootLift 0)).iso 1) =
      -(cocharPush (AddMonoidHom.id ℤ) (y.framing () cosetBase - x.framing () cosetBase) 1)
    rw [cocharPush_id_one, map_sub, hy, hx]
    abel

/-- At the root pair of `SL₂` the action of the spectral data of type `(𝒪^×, 0)` is transitive
(§A.2, p. 72): any two spectral data `x`, `y` for `(R, R)` differ by one of them, `y = x ⊗ e`. -/
theorem rootSpectralDatum_transitive :
    ∃ e : EquivariantSpectralDatum datumProjLine, y.bundle = x.bundle + e.bundle ∧
      (∀ n, (y.twist n).iso = (x.twist n).iso + e.equivariance n.weyl) ∧
      ∀ i n, y.framing i n = x.framing i n + e.framing i := by
  refine ⟨rootDiffDatum x y, ?_, fun n => ?_, fun i n => ?_⟩
  · rw [rootPreDatum_bundle x.toSpectralPreDatum, rootPreDatum_bundle y.toSpectralPreDatum]
    exact (add_zero _).symm
  · show (y.twist n).iso = (x.twist n).iso + twistDiff x y (rootSection n.weyl)
    rw [← twistDiff_eq]
    unfold twistDiff
    abel
  · obtain ⟨⟩ := i
    have hy := DFunLike.congr_fun (y.framing_torsor () _ cosetBase n (coset_eq n)) 1
    have hx := DFunLike.congr_fun (x.framing_torsor () _ cosetBase n (coset_eq n)) 1
    erw [cocharPush_id_one, cocharPush_id_one] at hy hx
    show _ = _ + (y.framing () cosetBase - x.framing () cosetBase)
    rw [hy, hx]
    abel

end RootPairTorsor

section RootPairTerms

open Canon.Models.SignCharacterComplex

/-- The lift `(s, 1)` of the reflection in `Aut_R(L)` at the root pair of `SL₂`, `L = 𝒪(-1)`:
an element of the non-split extension `ᴸT → Aut_R(L) → W`, whose kernel is `ᴸT`
(`rootPairSL2_exact`). -/
def rootReflection : TwistedAut rootPairSL2 rootBundle := rootLift 0

/-- `rootReflection` lies over the reflection. -/
theorem rootReflection_weyl : rootReflection.weyl = s := rfl

/-- `rootReflection` squares to `α^∨(-1)`, as a lift `n` of the reflection in the normaliser of
the torus of `SL₂` (`n² = -1`). -/
theorem rootReflection_sq :
    rootReflection * rootReflection =
      TwistedAut.torusHom (Multiplicative.ofAdd signChar) :=
  rootPairSL2_sq rootReflection rfl

/-- Separation: `rootReflection` does not have order `2`, while `reflectionLiftDeg` does
(`reflectionLiftDeg_sq_one`). -/
theorem rootReflection_sq_ne_one : rootReflection * rootReflection ≠ 1 :=
  rootPairSL2_lift_sq_ne_one rootReflection rfl

/-- The triple `(L, i, b)` underlying `rootSpectralDatum`: `L = 𝒪(-1)`, twist the identity of
`N(ᴸT) = Aut_R(L)`, framing `b(n) = -i(n)|_{D^α}`. -/
def rootPreDatum : SpectralPreDatum rootPairSL2 TwistedAut.weylHom TwistedAut.torusHom cosetSL2 :=
  rootSpectralDatum.toSpectralPreDatum

/-- At `rootPreDatum` the bundle is `𝒪(-1)`, as it is for every pre-datum over the root pair
(`rootPreDatum_bundle`). -/
theorem rootPreDatum_bundle_eq : rootPreDatum.bundle = rootBundle :=
  rootPreDatum_bundle rootPreDatum

/-- The triple of `rootPreDatum` with its framing shifted by a constant `q` on `D^α`. -/
def rootPreDatumShift (q : Additive ℂˣ × Additive ℂˣ) :
    SpectralPreDatum rootPairSL2 TwistedAut.weylHom TwistedAut.torusHom cosetSL2 :=
  { rootPreDatum with
    framing := fun i n => rootPreDatum.framing i n + q
    framing_torsor := fun i c n n' h => by
      rw [map_add, rootPreDatum.framing_torsor i c n n' h, ← map_add]
      congr 1
      abel }

/-- Non-instance at the root pair: a framing shifted by `q ≠ 0` fails `[C]`. -/
theorem rootPreDatumShift_not_compatible (q : Additive ℂˣ × Additive ℂˣ) (hq : q ≠ 0) :
    ¬ (rootPreDatumShift q).Compatible := fun h => by
  have h1 := DFunLike.congr_fun (h () cosetBase) 1
  change datumProjLine.restrict () (cosetBase.1.1.iso 1) + 0 =
    -(cocharPush (AddMonoidHom.id ℤ) (-(datumProjLine.restrict () (cosetBase.1.1.iso 1)) + q) 1)
    at h1
  rw [cocharPush_id_one, neg_add, neg_neg, add_zero] at h1
  exact hq (neg_eq_zero.mp (add_eq_left.mp h1.symm))

/-- Separation: at `rootPreDatum` the twist of every element over the reflection has order
other than `2`. -/
theorem rootPreDatum_twist_sq_ne_one (n : normalizerSL2) (hn : n.weyl = s) :
    rootPreDatum.twist n * rootPreDatum.twist n ≠ 1 :=
  rootPairSL2_lift_sq_ne_one (rootPreDatum.twist n) ((rootPreDatum.twist_weyl n).trans hn)

/-- Separation: at `rootSpectralDatum` the twist of every element over the reflection has order
other than `2`. -/
theorem rootSpectralDatum_twist_sq_ne_one (n : normalizerSL2) (hn : n.weyl = s) :
    rootSpectralDatum.twist n * rootSpectralDatum.twist n ≠ 1 :=
  rootPreDatum_twist_sq_ne_one n hn

/-- At the degenerate competitor `coboundaryPreDatum` the twist of the lift `(0, s)` of the
reflection has order `2`. Holds of any homomorphism out of `splitNormalizer`. -/
theorem coboundaryPreDatum_twist_sq_one :
    coboundaryPreDatum.twist (SemidirectProduct.inr s) *
      coboundaryPreDatum.twist (SemidirectProduct.inr s) = 1 :=
  coboundaryPair_lift_sq_one

/-- At the degenerate competitor `coboundaryDatum` the twist of the lift `(0, s)` of the
reflection has order `2`. Holds of any homomorphism out of `splitNormalizer`. -/
theorem coboundaryDatum_twist_sq_one :
    coboundaryDatum.twist (SemidirectProduct.inr s) *
      coboundaryDatum.twist (SemidirectProduct.inr s) = 1 :=
  coboundaryPair_lift_sq_one

/-- The pair over `datumProjLine` with the objects `R^w` of the root pair and `ϖ ≡ 0`. -/
def splitRootPair : CompatiblePair datumProjLine where
  obj := rootObj
  trans _ _ := 0
  trans_hom w w' := by
    have h := rootPairSL2.trans_hom w w'
    rw [show datumProjLine.d = 0 from rfl, AddMonoidHom.zero_comp] at h ⊢
    exact h
  trans_assoc a _ _ := by rw [map_zero]
  rootIso _ := 0

/-- Over `ϖ ≡ 0`, every lift `g` of the reflection in `Aut_S(L)` has `g²` with isomorphism `0`. -/
theorem splitRootPair_sq_iso {L : ℤ →+ ℚ} (g : TwistedAut splitRootPair L) (hg : g.weyl = s) :
    (g * g).iso 1 = 0 := by
  show g.iso 1 + torusTransport (Additive ℂˣ) g.weyl g.iso 1 - 0 = 0
  rw [hg]
  show g.iso 1 + g.iso (s⁻¹ • 1) - 0 = 0
  rw [s_inv, s_smul, ← map_add, add_neg_cancel, map_zero, sub_zero]

/-- Non-instance: over the pair with the same `R^w` and `ϖ ≡ 0` there is no triple twisted by
`N(ᴸT)`: `rootReflection² = α^∨(-1)` in `N`, while over `ϖ ≡ 0` every lift of `s` squares to an
isomorphism `0`. -/
theorem isEmpty_spectralPreDatum_splitRootPair :
    IsEmpty (SpectralPreDatum splitRootPair (TwistedAut.weylHom (S := rootPairSL2)
      (L := rootBundle)) TwistedAut.torusHom cosetSL2) := by
  refine ⟨fun x => ?_⟩
  have hsq := congrArg x.twist rootReflection_sq
  rw [map_mul, x.twist_torus] at hsq
  have h1 := DFunLike.congr_fun (congrArg TwistedAut.iso hsq) 1
  rw [splitRootPair_sq_iso _ ((x.twist_weyl rootReflection).trans rootReflection_weyl)] at h1
  change (0 : Additive ℂˣ) = 0 + signChar 1 at h1
  exact signChar_one_ne_zero ((zero_add _).symm.trans h1.symm)

end RootPairTerms

section EquivariantDeg

/-- The action of `equivariantDeg` on `coboundaryDatum` (§A.2, p. 72): the bundle moves by `χ ↦ χ`
and the framing by `-2`. -/
theorem coboundaryDatum_tensor_equivariantDeg :
    ∃ y : SpectralDatum coboundaryPair (SemidirectProduct.rightHom (φ := torusWeylAction))
      (SemidirectProduct.inl (φ := torusWeylAction)) fullCoset,
      y.bundle = halfDegBundle + Int.castAddHom ℚ ∧
        ∀ i n, y.framing i n = coboundaryDatum.framing i n - 2 := by
  obtain ⟨y, hb, hf⟩ := spectralDatum_tensor coboundaryDatum equivariantDeg
  exact ⟨y, hb, fun i n => (hf i n).trans (sub_eq_add_neg _ _).symm⟩

/-- Separation: the equivariant structure of `equivariantDeg` at the reflection is not zero, as
it is for every norm `torusNorm` (`torusNorm_equivariance`). -/
theorem equivariantDeg_equivariance_s_ne_zero : equivariantDeg.equivariance s ≠ 0 := fun h => by
  have h1 := congrArg Prod.fst (DFunLike.congr_fun h 1)
  change (1 : ℚ) - (-1 : ℤ) = 0 at h1
  norm_num at h1

/-- The norm `Nm(F)` carries the zero equivariant structure. -/
theorem torusNorm_equivariance (F : ℤ →+ ℚ) (w : Wg) :
    (torusNorm datumDeg F).equivariance w = 0 := rfl

/-- Separation: the reflection moves the bundle of `equivariantDeg` (`s ⋆ L = -L ≠ L`). -/
theorem equivariantDeg_bundle_moved :
    torusTransport ℚ s equivariantDeg.bundle ≠ equivariantDeg.bundle := fun h => by
  have h1 := DFunLike.congr_fun h 1
  rw [torusTransport_s_rat] at h1
  change -((1 : ℤ) : ℚ) = ((1 : ℤ) : ℚ) at h1
  norm_num at h1

end EquivariantDeg

section FunctionModel

open Canon.Models.SignCharacterComplex

/-- Divisors `a·[1] + b·[-1]` on the two points `±1` of `ℙ¹`, as pairs `(a, b)`. -/
def PointDiv : Type := ℤ × ℤ

/-- Divisors add pointwise. -/
scoped instance : AddCommGroup PointDiv := inferInstanceAs (AddCommGroup (ℤ × ℤ))

/-- The reflection swaps the two points: `s · (a, b) = (b, a)`. -/
def pointSwap (w : Wg) (p : PointDiv) : PointDiv :=
  if w = s then (Prod.swap p : ℤ × ℤ) else p

/-- The unit fixes both points. -/
theorem pointSwap_one (p : PointDiv) : pointSwap 1 p = p := if_neg s_ne_one.symm

/-- The reflection swaps the two points. -/
theorem pointSwap_s (p : PointDiv) : pointSwap s p = (Prod.swap p : ℤ × ℤ) := if_pos rfl

/-- `{±1}` acts on divisors on `±1` by `z ↦ -z`. -/
scoped instance : DistribMulAction Wg PointDiv where
  smul := pointSwap
  one_smul := pointSwap_one
  mul_smul a b p := by
    show pointSwap (a * b) p = pointSwap a (pointSwap b p)
    rcases wg_cases a with rfl | rfl <;> rcases wg_cases b with rfl | rfl <;>
      simp only [one_mul, mul_one, s_mul_s, pointSwap_one, pointSwap_s] <;> rfl
  smul_zero w := by
    show pointSwap w 0 = 0
    rcases wg_cases w with rfl | rfl
    · exact pointSwap_one 0
    · rw [pointSwap_s]; rfl
  smul_add w p q := by
    show pointSwap w (p + q) = pointSwap w p + pointSwap w q
    rcases wg_cases w with rfl | rfl
    · rw [pointSwap_one, pointSwap_one, pointSwap_one]
    · rw [pointSwap_s, pointSwap_s, pointSwap_s]; rfl

/-- The divisor `[1]` of the point `1`. -/
def divOne : PointDiv := ((1, 0) : ℤ × ℤ)

/-- The reflection swaps the two points. -/
theorem s_smul_pointDiv (p : PointDiv) : s • p = (Prod.swap p : ℤ × ℤ) := pointSwap_s p

/-- The coefficient of a divisor at the point `1`. -/
def coeffOne : PointDiv →+ ℤ := AddMonoidHom.fst ℤ ℤ

/-- The divisor of `c · f^k`: `k·[1] - k·[-1]`. -/
def divFun : Additive ℂˣ × ℤ →+ PointDiv :=
  ((AddMonoidHom.id ℤ).prod (-AddMonoidHom.id ℤ)).comp (AddMonoidHom.snd (Additive ℂˣ) ℤ)

/-- The divisor of `c · f^k` is `(k, -k)`. -/
@[simp] lemma divFun_apply (κ : Additive ℂˣ × ℤ) : divFun κ = ((κ.2, -κ.2) : ℤ × ℤ) := rfl

/-- The values of `c · f^k` at the two points `0`, `∞` of `D^α`: `c · (-1)^k` and `c`. -/
def restrictFun : Additive ℂˣ × ℤ →+ Additive ℂˣ × Additive ℂˣ :=
  ((AddMonoidHom.fst _ _) + signChar.comp (AddMonoidHom.snd _ _)).prod (AddMonoidHom.fst _ _)

/-- Line bundles on `ℙ¹` with the deck transformation `z ↦ -z` of `z ↦ z²`: isomorphisms
`c · f^k` (`P₁ = ℂ^× × ℤ`, `f = (z - 1)/(z + 1)`, `s^* f = f⁻¹`, so `s · (c, k) = (c, -k)`),
objects divisors on `±1` (`P₀ = ℤ²`, swapped by `s`), `d` the divisor, constants `c ↦ (c, 0)`,
restriction the values at `0` and `∞`, reflection `s`, coroot `α^∨ = id`. -/
def datumFun : PicardDatum Wg ℤ (Additive ℂˣ × ℤ) PointDiv (Additive ℂˣ)
    (fun _ : Unit => Additive ℂˣ × Additive ℂˣ) where
  d := divFun
  d_smul w κ := by
    rcases wg_cases w with rfl | rfl
    · rw [one_smul, one_smul]
    · rw [s_smul_pointDiv]
      show (((s • κ).2, -(s • κ).2) : ℤ × ℤ) = (-κ.2, κ.2)
      rw [Prod.smul_snd, s_smul, neg_neg]
  reflection _ := s
  reflection_mul_self _ := by decide
  root _ := 2
  coroot _ := AddMonoidHom.id ℤ
  coroot_root _ := rfl
  reflection_smul _ := s_smul_eq
  restrict _ := restrictFun
  restrict_reflection_smul _ κ := by
    refine Prod.ext ?_ rfl
    show κ.1 + signChar (s • κ.2) = κ.1 + signChar κ.2
    rw [s_smul, signChar_neg]
  const := AddMonoidHom.inl _ _
  d_const _ := rfl
  const_smul w a := by
    refine Prod.ext rfl ?_
    show w • (0 : ℤ) = 0
    exact smul_zero w

/-- Identification: the automorphisms of the trivial bundle are the constants, `ker d = ℂ^×`. -/
theorem datumFun_d_eq_zero_iff (κ : Additive ℂˣ × ℤ) :
    datumFun.d κ = 0 ↔ ∃ c, datumFun.const c = κ := by
  constructor
  · intro h
    have h2 : κ.2 = 0 := congrArg Prod.fst h
    exact ⟨κ.1, Prod.ext rfl h2.symm⟩
  · rintro ⟨c, rfl⟩
    exact datumFun.d_const c

/-- Identification: a divisor is principal exactly when its degree is `0`, `Pic(ℙ¹) = ℤ`. -/
theorem datumFun_d_range (p : PointDiv) :
    (∃ κ, datumFun.d κ = p) ↔ (show ℤ × ℤ from p).1 + (show ℤ × ℤ from p).2 = 0 := by
  constructor
  · rintro ⟨κ, rfl⟩
    show κ.2 + -κ.2 = 0
    exact add_neg_cancel _
  · intro h
    refine ⟨(0, (show ℤ × ℤ from p).1), Prod.ext rfl ?_⟩
    show -(show ℤ × ℤ from p).1 = (show ℤ × ℤ from p).2
    omega

/-- Separation: in `datumFun` the divisor `[1]` of a point is not principal (`d` is not onto),
while in `datumDeg` `d = snd` is onto (`datumDeg_d_surjective`). -/
theorem datumFun_d_not_surjective : ¬ Function.Surjective datumFun.d := fun h => by
  have h1 := (datumFun_d_range ((1, 0) : ℤ × ℤ)).mp (h _)
  norm_num at h1

/-- At the degenerate `datumDeg` the differential `d = snd` is onto: every bundle is trivial. -/
theorem datumDeg_d_surjective : Function.Surjective datumDeg.d :=
  fun q => ⟨(0, q), rfl⟩

/-- Separation: in `datumFun` the reflection moves an isomorphism (`s^* f = f⁻¹`) and a divisor,
while `W` acts trivially on both in `datumDeg` (`datumDeg_smul_trivial`). -/
theorem datumFun_smul_nontrivial :
    (s • ((0, 1) : Additive ℂˣ × ℤ) ≠ (0, 1)) ∧ s • divOne ≠ divOne := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h1 := congrArg Prod.snd h
    rw [Prod.smul_snd, s_smul] at h1
    norm_num at h1
  · rw [s_smul_pointDiv] at h
    have h1 := congrArg Prod.fst h
    change (0 : ℤ) = 1 at h1
    norm_num at h1

/-- At the degenerate `datumDeg`, `W` acts trivially on isomorphisms and on objects. -/
theorem datumDeg_smul_trivial (w : Wg) (κ : ℚ × ℚ) (q : ℚ) : w • κ = κ ∧ w • q = q :=
  ⟨rfl, rfl⟩

/-- Separation (no constants under the sign action): every Picard datum whose isomorphisms are
`ℤ` with the sign action has `const = 0`; `datumFun` places its constants in the `W`-fixed part
`ℂ^× × 0`. -/
theorem picardDatum_sign_const_eq_zero {P₀ A ι : Type*} [AddCommGroup P₀]
    [DistribMulAction Wg P₀] [AddCommGroup A] {Q : ι → Type*} [∀ i, AddCommGroup (Q i)]
    (𝔇 : PicardDatum Wg ℤ ℤ P₀ A Q) : 𝔇.const = 0 := by
  refine AddMonoidHom.ext fun a => ?_
  have h := 𝔇.const_smul s a
  rw [s_smul] at h
  rw [AddMonoidHom.zero_apply]
  omega

/-- The divisor `O(x) = [x]` of a point `x ∈ {±1}`, `W`-equivariantly (`1 ↦ [1]`, `s ↦ [-1]`). -/
def pointDivisor : Wg →[Wg] PointDiv where
  toFun w := w • divOne
  map_smul' w x := mul_smul w x divOne

/-- At `datumFun`, the `W`-equivariant bundle `S^{μ,x̃}` of a point (§4.5.1,
formula (12)), for `μ = α^∨ = id` and `x̃ = 1`, is not zero (in every degree model it is), and it
is `W`-invariant (`pointBundle_invariant`). -/
theorem datumFun_pointBundle :
    pointBundle pointDivisor (AddMonoidHom.id ℤ) 1 ≠ 0 ∧
      ∀ w : Wg, torusTransport PointDiv w (pointBundle pointDivisor (AddMonoidHom.id ℤ) 1) =
        pointBundle pointDivisor (AddMonoidHom.id ℤ) 1 := by
  refine ⟨fun h => ?_, fun w => pointBundle_invariant pointDivisor _ 1 w⟩
  have h1 := congrArg coeffOne (DFunLike.congr_fun h 1)
  rw [pointBundle, sum_wg] at h1
  change (1 : ℤ) + 0 = 0 at h1
  norm_num at h1

/-- The source's `S^{μ,x̃}` at `datumFun`: its bundle is not zero. -/
theorem datumFun_normPointBundle_ne_zero :
    (normPointBundle datumFun pointDivisor (AddMonoidHom.id ℤ) 1).bundle ≠ 0 := by
  rw [normPointBundle_bundle]
  exact datumFun_pointBundle.1

end FunctionModel

section MonomialNormalizer

open Canon.Models.SignCharacterComplex

/-- The monomial elements of `SL₂(ℂ)`: `⟨a, 1⟩` is `diag(a, a⁻¹)` and `⟨a, s⟩` is the
antidiagonal matrix with entries `a`, `-a⁻¹` (`a ∈ ℂ^×`, written additively). Identification with
matrices of `SL₂(ℂ)` not proved here. -/
@[ext]
structure MonoN where
  /-- The entry `a`. -/ entry : Additive ℂˣ
  /-- Diagonal (`1`) or antidiagonal (`s`). -/ weyl : Wg

/-- The action of `W` on the torus `ℂ^×` of `SL₂`: `s` inverts. -/
def wSign (w : Wg) (a : Additive ℂˣ) : Additive ℂˣ := if w = s then -a else a

/-- The correction `-1` in `antidiag(a) · antidiag(b) = diag(-a b⁻¹)`. -/
def monoCocycle (w w' : Wg) : Additive ℂˣ := if w = s ∧ w' = s then signChar 1 else 0

/-- `-1` is its own inverse in `ℂ^×`. -/
theorem neg_signChar_one : -signChar 1 = signChar 1 :=
  neg_eq_of_add_eq_zero_left (signChar_add_self 1)

/-- Products of monomial matrices, the unit and inverses. -/
scoped instance : Mul MonoN := ⟨fun x y =>
  ⟨x.entry + wSign x.weyl y.entry + monoCocycle x.weyl y.weyl, x.weyl * y.weyl⟩⟩

/-- The product of monomial matrices in coordinates. -/
theorem MonoN.mk_mul_mk (a b : Additive ℂˣ) (w w' : Wg) :
    MonoN.mk a w * MonoN.mk b w' = ⟨a + wSign w b + monoCocycle w w', w * w'⟩ := rfl

/-- The unit matrix `diag(1, 1)`. -/
scoped instance : One MonoN := ⟨⟨0, 1⟩⟩

/-- `diag(a)⁻¹ = diag(a⁻¹)`, `antidiag(a)⁻¹ = antidiag(-a)`. -/
scoped instance : Inv MonoN := ⟨fun x => ⟨if x.weyl = s then x.entry + signChar 1 else -x.entry,
  x.weyl⁻¹⟩⟩

/-- The unit in coordinates. -/
theorem MonoN.one_def : (1 : MonoN) = ⟨0, 1⟩ := rfl

/-- The inverse in coordinates. -/
theorem MonoN.inv_mk (a : Additive ℂˣ) (w : Wg) :
    (MonoN.mk a w)⁻¹ = ⟨if w = s then a + signChar 1 else -a, w⁻¹⟩ := rfl

/-- The monomial matrices form a group. -/
scoped instance : Group MonoN := Group.ofLeftAxioms
  (fun x y z => by
    obtain ⟨a, w⟩ := x; obtain ⟨b, w'⟩ := y; obtain ⟨c, w''⟩ := z
    rcases wg_cases w with rfl | rfl <;> rcases wg_cases w' with rfl | rfl <;>
      rcases wg_cases w'' with rfl | rfl <;>
      simp only [MonoN.mk_mul_mk, wSign, monoCocycle, s_mul_s, s_ne_one.symm, mul_one, one_mul,
        if_true, if_false, and_self, and_false, MonoN.mk.injEq, neg_add,
        neg_neg, neg_signChar_one, and_true] <;> abel)
  (fun x => by
    obtain ⟨a, w⟩ := x
    rw [MonoN.one_def, MonoN.mk_mul_mk]
    simp only [wSign, monoCocycle, s_ne_one.symm, if_false, false_and, one_mul, zero_add,
      add_zero])
  (fun x => by
    obtain ⟨a, w⟩ := x
    rw [MonoN.inv_mk, MonoN.mk_mul_mk, MonoN.one_def]
    rcases wg_cases w with rfl | rfl
    · simp only [wSign, monoCocycle, s_ne_one.symm, if_false, false_and, inv_one, mul_one,
        neg_add_cancel, add_zero]
    · simp only [wSign, monoCocycle, if_true, and_self, s_inv, s_mul_s, MonoN.mk.injEq,
        and_true]
      rw [← signChar_add_self 1]
      abel)

/-- The projection `N → W` of a monomial matrix to its pattern. -/
def monoWeyl : MonoN →* Wg where
  toFun x := x.weyl
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The torus `ᴸT = Hom(ℤ, ℂ^×) → N`, `t ↦ diag(t(1), t(1)⁻¹)`. -/
def monoTorus : Multiplicative (ℤ →+ Additive ℂˣ) →* MonoN where
  toFun t := ⟨Multiplicative.toAdd t 1, 1⟩
  map_one' := rfl
  map_mul' t t' := by
    rw [MonoN.mk_mul_mk]
    simp only [wSign, monoCocycle, s_ne_one.symm, if_false, false_and, mul_one, add_zero,
      toAdd_mul, AddMonoidHom.add_apply]

/-- The antidiagonal lift `n = antidiag(1, -1)` of the reflection squares to `-1`. -/
theorem monoN_sq :
    (MonoN.mk 0 s) * (MonoN.mk 0 s) = monoTorus (Multiplicative.ofAdd signChar) := by
  rw [MonoN.mk_mul_mk]
  show MonoN.mk _ _ = MonoN.mk (signChar 1) 1
  simp only [wSign, monoCocycle, if_true, and_self, s_mul_s, neg_zero, add_zero, zero_add]

/-- `w ⋆ 𝒪(-1) = 𝒪(-1) ⊗ R^w` for both `w ∈ W`, for any isomorphism `i` (`d = 0`). -/
theorem rootBundle_iso_hom (w : Wg) (i : ℤ →+ Additive ℂˣ) :
    datumProjLine.d.comp i + torusTransport ℚ w rootBundle = rootBundle + rootPairSL2.obj w := by
  rcases wg_cases w with rfl | rfl
  · rw [show datumProjLine.d = 0 from rfl, AddMonoidHom.zero_comp, zero_add, map_one,
      AddMonoid.End.one_apply]
    show rootBundle = rootBundle + rootObj 1
    rw [rootObj, if_neg s_ne_one.symm, add_zero]
  · exact (rootLift i).iso_hom

/-- A monomial matrix as an element of `Aut_R(𝒪(-1))`: `⟨a, w⟩ ↦ (w, χ ↦ a^χ)`. -/
def monoToAut (x : MonoN) : normalizerSL2 :=
  ⟨x.weyl, zmultiplesHom _ x.entry, rootBundle_iso_hom x.weyl _⟩

/-- The twist `N → Aut_R(𝒪(-1))` from the monomial matrices. -/
def monoTwist : MonoN →* normalizerSL2 where
  toFun := monoToAut
  map_one' := TwistedAut.ext rfl (by
    refine AddMonoidHom.ext_int ?_
    show (1 : ℤ) • (0 : Additive ℂˣ) = rootTrans 1 1 1
    rw [smul_zero, rootTrans_one_left]; rfl)
  map_mul' x y := TwistedAut.ext rfl (by
    obtain ⟨a, w⟩ := x; obtain ⟨b, w'⟩ := y
    refine AddMonoidHom.ext_int ?_
    show (1 : ℤ) • (a + wSign w b + monoCocycle w w') =
      (1 : ℤ) • a + w • ((w⁻¹ • (1 : ℤ)) • b) - rootTrans w w' 1
    rcases wg_cases w with rfl | rfl <;> rcases wg_cases w' with rfl | rfl <;>
      simp only [one_smul, inv_one, wSign, monoCocycle, rootTrans, s_ne_one.symm, if_true,
        if_false, and_self, false_and, and_false, s_inv, s_smul, neg_smul,
        AddMonoidHom.zero_apply, add_zero, sub_zero] <;>
      rfl)

/-- The monomial matrices are isomorphic to `Aut_R(𝒪(-1))`. -/
def monoEquiv : MonoN ≃* normalizerSL2 :=
  MulEquiv.ofBijective monoTwist ⟨fun x y h => by
    obtain ⟨a, w⟩ := x; obtain ⟨b, w'⟩ := y
    have hw : w = w' := congrArg TwistedAut.weyl h
    have ha := DFunLike.congr_fun (congrArg TwistedAut.iso h) 1
    change (1 : ℤ) • a = (1 : ℤ) • b at ha
    rw [one_smul, one_smul] at ha
    rw [ha, hw], fun g => ⟨⟨g.iso 1, g.weyl⟩, TwistedAut.ext rfl
      (AddMonoidHom.ext_int (one_smul ℤ (g.iso 1)))⟩⟩

/-- Non-instance: over the pair with the same `R^w` and `ϖ ≡ 0` there is no triple twisted by
the monomial matrices. -/
theorem isEmpty_spectralPreDatum_splitRootPair_mono
    (Lα : ∀ i : Unit, Set {n : MonoN // monoWeyl n = datumProjLine.reflection i}) :
    IsEmpty (SpectralPreDatum splitRootPair monoWeyl monoTorus Lα) := by
  refine ⟨fun x => ?_⟩
  have hsq := congrArg x.twist monoN_sq
  rw [map_mul, x.twist_torus] at hsq
  have h1 := DFunLike.congr_fun (congrArg TwistedAut.iso hsq) 1
  rw [splitRootPair_sq_iso _ (x.twist_weyl _)] at h1
  change (0 : Additive ℂˣ) = 0 + signChar 1 at h1
  exact signChar_one_ne_zero ((zero_add _).symm.trans h1.symm)

/-- The source's `L_α`: every monomial matrix over `s`. -/
def monoCoset : ∀ i : Unit, Set {n : MonoN // monoWeyl n = datumProjLine.reflection i} :=
  fun _ => Set.univ

/-- A triple over the root pair twisted by the monomial matrices: `L = 𝒪(-1)`, twist
`monoTwist`, framing `b(⟨a, s⟩) = -(a, a)` on `D^α`. -/
def monoPreDatum : SpectralPreDatum rootPairSL2 monoWeyl monoTorus monoCoset where
  bundle := rootBundle
  twist := monoTwist
  twist_weyl _ := rfl
  twist_torus t := TwistedAut.ext rfl (by
    refine AddMonoidHom.ext_int ?_
    show (1 : ℤ) • Multiplicative.toAdd t 1 = rootTrans 1 1 1 + Multiplicative.toAdd t 1
    rw [one_smul, rootTrans_one_left, AddMonoidHom.zero_apply, zero_add])
  framing i n := -datumProjLine.restrict i n.1.1.entry
  framing_torsor i c n n' h := by
    congr 1
    rw [h]
    show -datumProjLine.restrict i (cocharPush (AddMonoidHom.id ℤ) c 1 + wSign 1 n.1.1.entry +
      monoCocycle 1 n.1.1.weyl) =
        -datumProjLine.restrict i n.1.1.entry - datumProjLine.restrict i c
    simp only [cocharPush_id_one, wSign, monoCocycle, s_ne_one.symm, if_false, false_and,
      add_zero, map_add]
    abel

/-- The spectral datum over the root pair twisted by the monomial matrices. `[C]` holds by the
definition of the framing. -/
def monoSpectralDatum : SpectralDatum rootPairSL2 monoWeyl monoTorus monoCoset where
  toSpectralPreDatum := monoPreDatum
  compatible i n := by
    refine AddMonoidHom.ext_int ?_
    change datumProjLine.restrict i ((1 : ℤ) • n.1.1.entry) + 0 =
      -(cocharPush (AddMonoidHom.id ℤ) (-datumProjLine.restrict i n.1.1.entry) 1)
    rw [cocharPush_id_one, neg_neg, add_zero, one_smul]

/-- The twist of `monoPreDatum` is a bijection onto `Aut_R(L)`. -/
theorem monoPreDatum_twist_bijective : Function.Bijective monoPreDatum.twist :=
  monoEquiv.bijective

/-- Every pre-datum twisted by the monomial matrices has `L = 𝒪(-1)`. -/
theorem monoPreDatum_bundle
    (x : SpectralPreDatum rootPairSL2 monoWeyl monoTorus monoCoset) : x.bundle = rootBundle := by
  have h := DFunLike.congr_fun (x.twist (MonoN.mk 0 s)).iso_hom 1
  rw [x.twist_weyl] at h
  change (0 : ℚ) + s • x.bundle (s⁻¹ • 1) = x.bundle 1 + rootObj s 1 at h
  rw [s_inv, s_smul, map_neg] at h
  simp only [rootObj, if_true, smul_rat, zero_add] at h
  refine AddMonoidHom.ext_int ?_
  show x.bundle 1 = -((1 : ℤ) : ℚ)
  have h2 : (2 • Int.castAddHom ℚ) 1 = 2 := by norm_num
  rw [h2] at h
  push_cast
  linarith

/-- Separation: at `monoPreDatum` the twist of a lift of the reflection does not have order
`2`, while at `coboundaryPreDatum` it does (`coboundaryPreDatum_twist_sq_one`). -/
theorem monoPreDatum_twist_sq_ne_one :
    monoPreDatum.twist (MonoN.mk 0 s) * monoPreDatum.twist (MonoN.mk 0 s) ≠ 1 :=
  rootPairSL2_lift_sq_ne_one _ rfl

end MonomialNormalizer

section PGL2Regime

open Canon.Models.SignCharacterComplex

/-- `{±1}` acts trivially on `ℤ/2`. -/
scoped instance wgActionZMod2 : DistribMulAction Wg (ZMod 2) where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- Model (a): `W = {±1}`, `M = ℤ`, coroot `α^∨ = 2 • id` (`ᴸG = PGL₂`),
`A = P₁ = P₀ = Q = ℤ/2`, `d = 0`, constants and restriction the identity. -/
def datumPGLTors : PicardDatum Wg ℤ (ZMod 2) (ZMod 2) (ZMod 2) (fun _ : Unit => ZMod 2) where
  d := 0
  d_smul _ _ := rfl
  reflection _ := s
  reflection_mul_self _ := by decide
  root _ := 1
  coroot _ := 2 • AddMonoidHom.id ℤ
  coroot_root _ := rfl
  reflection_smul _ := s_smul_eq_two
  restrict _ := AddMonoidHom.id _
  restrict_reflection_smul _ _ := rfl
  const := AddMonoidHom.id _
  d_const _ := rfl
  const_smul _ _ := rfl

/-- The zero compatible pair over `datumPGLTors`. -/
def pglTorsPair : CompatiblePair datumPGLTors where
  obj _ := 0
  trans _ _ := 0
  trans_hom _ _ := by simp
  trans_assoc _ _ _ := by simp
  rootIso _ := 0

/-- The lift `(s, 0)` of the reflection in `Aut_R(0)` over `pglTorsPair`. -/
def pglTorsLift : TwistedAut pglTorsPair 0 := ⟨s, 0, by simp [pglTorsPair]⟩

/-- `L_α` in model (a): every element of `Aut_R(0)` over `s`. -/
def pglTorsCoset : ∀ i : Unit, Set {n : TwistedAut pglTorsPair 0 //
    TwistedAut.weylHom n = datumPGLTors.reflection i} :=
  fun _ => Set.univ

/-- In model (a) the coroot `2 • id` pushes every element of `ℤ/2` to `0`. -/
theorem pglTors_cocharPush_eq_zero (i : Unit) (q : ZMod 2) :
    cocharPush (datumPGLTors.coroot i) q = 0 := by
  refine AddMonoidHom.ext_int ?_
  show ((2 • AddMonoidHom.id ℤ) 1) • q = 0
  revert q
  decide

/-- The pre-datum of model (a): `L = 0`, the twist the identity of `Aut_R(0)`, framing `0`. The
framing law read through the coroot reads `0 = 0`. -/
def pglTorsPreDatum :
    SpectralPreDatum pglTorsPair TwistedAut.weylHom TwistedAut.torusHom pglTorsCoset where
  bundle := 0
  twist := MonoidHom.id _
  twist_weyl _ := rfl
  twist_torus _ := rfl
  framing _ _ := 0
  framing_torsor i _ _ _ _ := by rw [pglTors_cocharPush_eq_zero, pglTors_cocharPush_eq_zero]

/-- The coroot `2 • id` at the generator is `2`. -/
theorem two_smul_id_one : (2 • AddMonoidHom.id ℤ) 1 = 2 := rfl

/-- Every element of `ℂ^×` (written additively) is twice another: `ℂ` is algebraically closed. -/
theorem exists_add_self_eq_units (a : Additive ℂˣ) : ∃ b : Additive ℂˣ, b + b = a := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self ((Additive.toMul a : ℂˣ) : ℂ)
  have hz0 : z ≠ 0 := fun h0 => (Additive.toMul a).ne_zero (by rw [hz, h0, zero_mul])
  refine ⟨Additive.ofMul (Units.mk0 z hz0), Additive.toMul.injective (Units.ext ?_)⟩
  rw [toMul_add, toMul_ofMul, Units.val_mul, Units.val_mk0, ← hz]

/-- A chosen half `b` of `a ∈ ℂ^×` (written additively), `b + b = a`: a square root. -/
def halfUnit (a : Additive ℂˣ) : Additive ℂˣ := Classical.choose (exists_add_self_eq_units a)

/-- `halfUnit a` is a half of `a`. -/
theorem halfUnit_add_self (a : Additive ℂˣ) : halfUnit a + halfUnit a = a :=
  Classical.choose_spec (exists_add_self_eq_units a)

/-- Model (b), the intended regime: `W = {±1}`, `M = ℤ`, coroot `α^∨ = 2 • id` (`ᴸG = PGL₂`),
isomorphisms and constants `A = P₁ = Q = ℂ^×`, degrees `P₀ = ℚ`, `d = 0`, constants and
restriction the identity. -/
def datumPGL : PicardDatum Wg ℤ (Additive ℂˣ) ℚ (Additive ℂˣ) (fun _ : Unit => Additive ℂˣ) where
  d := 0
  d_smul _ _ := rfl
  reflection _ := s
  reflection_mul_self _ := by decide
  root _ := 1
  coroot _ := 2 • AddMonoidHom.id ℤ
  coroot_root _ := rfl
  reflection_smul _ := s_smul_eq_two
  restrict _ := AddMonoidHom.id _
  restrict_reflection_smul _ _ := rfl
  const := AddMonoidHom.id _
  d_const _ := rfl
  const_smul _ _ := rfl

/-- The zero compatible pair over `datumPGL`. -/
def pglPair : CompatiblePair datumPGL where
  obj _ := 0
  trans _ _ := 0
  trans_hom _ _ := by simp
  trans_assoc _ _ _ := by simp
  rootIso _ := 0

/-- The lift `(s, 0)` of the reflection in `Aut_R(0)` over `pglPair`. -/
def pglLift : TwistedAut pglPair 0 := ⟨s, 0, by simp [pglPair]⟩

/-- `L_α` in model (b): every element of `Aut_R(0)` over `s`. -/
def pglCoset : ∀ i : Unit, Set {n : TwistedAut pglPair 0 //
    TwistedAut.weylHom n = datumPGL.reflection i} :=
  fun _ => Set.univ

/-- In `Aut_R(0)` over `pglPair`, `τ(t) · n` has isomorphism `t + i(n)`. -/
theorem pgl_iso_torusHom_mul (t : Multiplicative (ℤ →+ Additive ℂˣ)) (n : TwistedAut pglPair 0) :
    (TwistedAut.torusHom t * n).iso = Multiplicative.toAdd t + n.iso := by
  show (0 : ℤ →+ Additive ℂˣ) + (AddMonoidHom.id _).comp (Multiplicative.toAdd t) +
    torusTransport (Additive ℂˣ) 1 n.iso - 0 = _
  rw [map_one, AddMonoid.End.one_apply, AddMonoidHom.id_comp]
  abel

/-- The pre-datum of model (b): `L = 0`, the twist the identity of `Aut_R(0)`, framing
`b(n) = -½ i(n)(1)` (a square root of `i(n)(1)⁻¹` in `ℂ^×`). -/
def pglPreDatum : SpectralPreDatum pglPair TwistedAut.weylHom TwistedAut.torusHom pglCoset where
  bundle := 0
  twist := MonoidHom.id _
  twist_weyl _ := rfl
  twist_torus _ := rfl
  framing i n := -halfUnit (datumPGL.restrict i (n.1.1.iso 1))
  framing_torsor i c n n' h := by
    obtain ⟨⟩ := i
    have hn : n'.1.1.iso 1 = c + c + n.1.1.iso 1 := by
      rw [h, pgl_iso_torusHom_mul, toAdd_ofAdd, AddMonoidHom.add_apply]
      congr 1
      show ((2 • AddMonoidHom.id ℤ) 1) • c = c + c
      rw [two_smul_id_one, two_zsmul]
    refine AddMonoidHom.ext_int ?_
    show ((2 • AddMonoidHom.id ℤ) 1) • (-halfUnit (n'.1.1.iso 1)) =
      ((2 • AddMonoidHom.id ℤ) 1) • (-halfUnit (n.1.1.iso 1) - c)
    rw [two_smul_id_one, two_zsmul, two_zsmul, ← neg_add, halfUnit_add_self, hn,
      show -(c + c + n.1.1.iso 1) =
        -(c + c + (halfUnit (n.1.1.iso 1) + halfUnit (n.1.1.iso 1))) by
          rw [halfUnit_add_self]]
    abel

/-- The spectral datum of model (b): `pglPreDatum` satisfies `[C]` (`rootIso = 0`). -/
def pglSpectralDatum :
    SpectralDatum pglPair TwistedAut.weylHom TwistedAut.torusHom pglCoset where
  toSpectralPreDatum := pglPreDatum
  compatible i n := by
    obtain ⟨⟩ := i
    refine AddMonoidHom.ext_int ?_
    show n.1.1.iso 1 + 0 = -(((2 • AddMonoidHom.id ℤ) 1) • (-halfUnit (n.1.1.iso 1)))
    rw [two_smul_id_one, two_zsmul, ← neg_add, neg_neg, halfUnit_add_self, add_zero]

/-- Model (a) (`ᴸG = PGL₂`, constants `ℤ/2`): a pre-datum exists, with `L_α`
not empty. -/
theorem nonempty_spectralPreDatum_pgl :
    Nonempty (SpectralPreDatum pglTorsPair TwistedAut.weylHom TwistedAut.torusHom
      pglTorsCoset) ∧ Nonempty (pglTorsCoset ()) :=
  ⟨⟨pglTorsPreDatum⟩, ⟨⟨⟨pglTorsLift, rfl⟩, trivial⟩⟩⟩

/-- Model (b), the intended regime: the constant `-1` is killed by the coroot, `α^∨(-1) = 1`,
but not by restriction to `D^α`; so the literal law at `n' = n` would fail there. -/
theorem pgl_torsion_constant :
    cocharPush (datumPGL.coroot ()) (signChar 1) = 0 ∧
      datumPGL.restrict () (datumPGL.const (signChar 1)) ≠ 0 := by
  refine ⟨AddMonoidHom.ext_int ?_, signChar_one_ne_zero⟩
  show ((2 • AddMonoidHom.id ℤ) 1) • signChar 1 = 0
  rw [two_smul_id_one, two_zsmul, signChar_add_self]

/-- A non-degenerate case, model (b) (`ᴸG = PGL₂`, constants `ℂ^×`): a spectral datum
exists on `L_α` = every element over `s` (not empty), with the framing law read
through the coroot and `[C]`. -/
theorem nonempty_spectralDatum_pgl_units :
    Nonempty (SpectralDatum pglPair TwistedAut.weylHom TwistedAut.torusHom pglCoset) ∧
      Nonempty (pglCoset ()) :=
  ⟨⟨pglSpectralDatum⟩, ⟨⟨⟨pglLift, rfl⟩, trivial⟩⟩⟩

end PGL2Regime

section FramingLaw

variable {W M P₁ P₀ A ι N : Type*} [Group W] [AddCommGroup M] [DistribMulAction W M]
  [AddCommGroup P₁] [AddCommGroup P₀] [DistribMulAction W P₁] [DistribMulAction W P₀]
  [AddCommGroup A] {Q : ι → Type*} [∀ i, AddCommGroup (Q i)] [Group N]
  {𝔇 : PicardDatum W M P₁ P₀ A Q} {R : CompatiblePair 𝔇} {ν : N →* W}
  {τ : Multiplicative (M →+ A) →* N} {Lα : ∀ i, Set {n : N // ν n = 𝔇.reflection i}}

/-- The framing law read through the coroot follows from the twist's restriction to `ᴸT` and
`[C]`: on spectral data the field `framing_torsor` is implied, and is not used here. -/
theorem framing_torsor_of_compatible (x : SpectralPreDatum R ν τ Lα) (hx : x.Compatible)
    (i : ι) (c : A) (n n' : Lα i)
    (h : n'.1.1 = τ (Multiplicative.ofAdd (cocharPush (𝔇.coroot i) c)) * n.1.1) :
    cocharPush (𝔇.coroot i) (x.framing i n') =
      cocharPush (𝔇.coroot i) (x.framing i n - 𝔇.restrict i (𝔇.const c)) := by
  have hT : R.trans 1 1 = R.trans 1 (ν n.1.1) := by
    have h' := R.trans_assoc 1 1 (ν n.1.1)
    rw [one_mul, one_mul, map_one, AddMonoid.End.one_apply] at h'
    exact add_right_cancel h'
  have hiso : (x.twist n'.1.1).iso =
      (x.twist n.1.1).iso + 𝔇.const.comp (cocharPush (𝔇.coroot i) c) := by
    rw [h, map_mul, x.twist_torus]
    show R.trans 1 1 + 𝔇.const.comp (cocharPush (𝔇.coroot i) c) +
      torusTransport P₁ 1 (x.twist n.1.1).iso - R.trans 1 (x.twist n.1.1).weyl = _
    rw [x.twist_weyl, ← hT, map_one, AddMonoid.End.one_apply]
    abel
  have hc : (𝔇.restrict i).comp (𝔇.const.comp (cocharPush (𝔇.coroot i) c)) =
      cocharPush (𝔇.coroot i) (𝔇.restrict i (𝔇.const c)) := by
    ext χ
    simp only [cocharPush, AddMonoidHom.mk'_apply, AddMonoidHom.comp_apply, zmultiplesHom_apply,
      map_zsmul]
  have h1 := hx i n'
  rw [hiso, AddMonoidHom.comp_add, hc, add_right_comm, hx i n] at h1
  rw [map_sub, ← neg_neg (cocharPush (𝔇.coroot i) (x.framing i n')), ← h1]
  abel

end FramingLaw

/-- Where the push along the coroot is injective (`α^∨` primitive, as for `ᴸG = SL₂`), the
framing law holds literally (a formula the page does not print): `b(τ(α^∨ c)·n) = b(n) - c`.
Catalogue: rt-def-lg-spectral-datum-type-bundle-twist-framing-conditions. -/
theorem framing_torsor_of_cocharPush_injective {W M P₁ P₀ A ι N : Type} [Group W]
    [AddCommGroup M] [DistribMulAction W M] [AddCommGroup P₁] [AddCommGroup P₀]
    [DistribMulAction W P₁] [DistribMulAction W P₀] [AddCommGroup A] {Q : ι → Type}
    [∀ i, AddCommGroup (Q i)] [Group N] {𝔇 : PicardDatum W M P₁ P₀ A Q}
    {R : CompatiblePair 𝔇} {ν : N →* W} {τ : Multiplicative (M →+ A) →* N}
    {Lα : ∀ i, Set {n : N // ν n = 𝔇.reflection i}} (x : SpectralPreDatum R ν τ Lα) (i : ι)
    (hinj : Function.Injective (cocharPush (P := Q i) (𝔇.coroot i))) (c : A) (n n' : Lα i)
    (h : n'.1.1 = τ (Multiplicative.ofAdd (cocharPush (𝔇.coroot i) c)) * n.1.1) :
    x.framing i n' = x.framing i n - 𝔇.restrict i (𝔇.const c) :=
  hinj (x.framing_torsor i c n n' h)

section Isomorphism

variable {W M P₁ P₀ A ι : Type*} [Group W] [AddCommGroup M] [DistribMulAction W M]
  [AddCommGroup P₁] [AddCommGroup P₀] [DistribMulAction W P₁] [DistribMulAction W P₀]
  [AddCommGroup A] {Q : ι → Type*} [∀ i, AddCommGroup (Q i)]
  {𝔇 : PicardDatum W M P₁ P₀ A Q}

/-- The difference of an isomorphism and its reflection, restricted to `D^α`, is the push-forward
of its value at the root along the coroot. -/
theorem restrict_sub_torusTransport (i : ι) (κ : M →+ P₁) :
    (𝔇.restrict i).comp (κ - torusTransport P₁ (𝔇.reflection i) κ) =
      cocharPush (𝔇.coroot i) (𝔇.restrict i (κ (𝔇.root i))) := by
  ext χ
  have h : (𝔇.reflection i)⁻¹ = 𝔇.reflection i := inv_eq_of_mul_eq_one_left (𝔇.reflection_mul_self i)
  rw [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, map_sub, torusTransport_apply,
    𝔇.restrict_reflection_smul, h, 𝔇.reflection_smul, map_sub, map_sub, map_zsmul, map_zsmul,
    sub_sub_cancel]
  rfl

/-- Having a spectral datum depends only on the isomorphism class: a bundle isomorphic to one with
a spectral datum has a spectral datum. -/
theorem exists_equivariantSpectralDatum_of_iso {W M P₁ P₀ A ι : Type*} [Group W] [AddCommGroup M]
    [DistribMulAction W M] [AddCommGroup P₁] [AddCommGroup P₀] [DistribMulAction W P₁]
    [DistribMulAction W P₀] [AddCommGroup A] {Q : ι → Type*} [∀ i, AddCommGroup (Q i)]
    {𝔇 : PicardDatum W M P₁ P₀ A Q} (x : EquivariantSpectralDatum 𝔇) (κ : M →+ P₁) :
    ∃ y : EquivariantSpectralDatum 𝔇, y.bundle = x.bundle + 𝔇.d.comp κ := by
  have hd (w : W) : 𝔇.d.comp (torusTransport P₁ w κ) = torusTransport P₀ w (𝔇.d.comp κ) := by
    ext; simp only [AddMonoidHom.comp_apply, torusTransport_apply, 𝔇.d_smul]
  refine ⟨⟨x.bundle + 𝔇.d.comp κ, fun w => x.equivariance w + (κ - torusTransport P₁ w κ),
    fun w => ?_, fun w w' => ?_, fun i => x.framing i - 𝔇.restrict i (κ (𝔇.root i)),
    fun i => ?_⟩, rfl⟩
  · rw [AddMonoidHom.comp_add, AddMonoidHom.comp_sub, hd, map_add]
    nth_rw 2 [← x.equivariance_hom w]
    abel
  · rw [x.equivariance_mul, map_mul, map_add, map_sub, AddMonoid.End.coe_mul, Function.comp_apply]
    abel
  · rw [AddMonoidHom.comp_add, x.compatible, restrict_sub_torusTransport, map_sub]
    abel

variable {N : Type*} [Group N] {R : CompatiblePair 𝔇} {ν : N →* W}
  {τ : Multiplicative (M →+ A) →* N} {Lα : ∀ i, Set {n : N // ν n = 𝔇.reflection i}}

/-- The twisted automorphisms of a bundle and of an isomorphic one. -/
def conjIso {L : M →+ P₀} (κ : M →+ P₁) : TwistedAut R L →* TwistedAut R (L + 𝔇.d.comp κ) where
  toFun a := ⟨a.weyl, a.iso + (κ - torusTransport P₁ a.weyl κ), by
    have hd : 𝔇.d.comp (torusTransport P₁ a.weyl κ) = torusTransport P₀ a.weyl (𝔇.d.comp κ) := by
      ext; simp only [AddMonoidHom.comp_apply, torusTransport_apply, 𝔇.d_smul]
    rw [AddMonoidHom.comp_add, AddMonoidHom.comp_sub, hd, map_add, add_right_comm L,
      ← a.iso_hom]
    abel⟩
  map_one' := TwistedAut.ext rfl (by
    show R.trans 1 1 + (κ - torusTransport P₁ 1 κ) = R.trans 1 1
    rw [map_one, AddMonoid.End.one_apply, sub_self, add_zero])
  map_mul' a b := TwistedAut.ext rfl (by
    show a.iso + torusTransport P₁ a.weyl b.iso - R.trans a.weyl b.weyl +
        (κ - torusTransport P₁ (a.weyl * b.weyl) κ) =
      a.iso + (κ - torusTransport P₁ a.weyl κ) +
        torusTransport P₁ a.weyl (b.iso + (κ - torusTransport P₁ b.weyl κ)) -
        R.trans a.weyl b.weyl
    rw [map_mul, map_add, map_sub, AddMonoid.End.coe_mul, Function.comp_apply]
    abel)

/-- A bundle isomorphic to one with a spectral datum for a compatible pair has one too. -/
theorem exists_spectralDatum_of_iso (x : SpectralDatum R ν τ Lα) (κ : M →+ P₁) :
    ∃ y : SpectralDatum R ν τ Lα, y.bundle = x.bundle + 𝔇.d.comp κ := by
  refine ⟨⟨⟨x.bundle + 𝔇.d.comp κ, (conjIso κ).comp x.twist, fun n => x.twist_weyl n, fun t => ?_,
    fun i n => x.framing i n - 𝔇.restrict i (κ (𝔇.root i)), fun i c n n' h => ?_⟩, fun i n => ?_⟩,
    rfl⟩
  · refine TwistedAut.ext (show (x.twist (τ t)).weyl = 1 by rw [x.twist_torus]; rfl) ?_
    show (x.twist (τ t)).iso + (κ - torusTransport P₁ (x.twist (τ t)).weyl κ) = _
    rw [x.twist_torus]
    show _ + (κ - torusTransport P₁ 1 κ) = _
    rw [map_one, AddMonoid.End.one_apply, sub_self, add_zero]
    rfl
  · rw [map_sub, x.framing_torsor i c n n' h, ← map_sub]
    congr 1
    abel
  · show (𝔇.restrict i).comp ((x.twist n.1.1).iso +
        (κ - torusTransport P₁ (x.twist n.1.1).weyl κ)) + R.rootIso i =
      -cocharPush (𝔇.coroot i) (x.framing i n - 𝔇.restrict i (κ (𝔇.root i)))
    rw [x.twist_weyl, n.1.2, AddMonoidHom.comp_add, restrict_sub_torusTransport, map_sub,
      neg_sub, add_right_comm, x.compatible i n]
    abel

end Isomorphism

end AlgebraicGeometry.Cameral.SpectralDataSanity
