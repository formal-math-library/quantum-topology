/-
Slices for the phase rotations of a real Banach space.
-/
import Canon.Lemmas.Analysis.ParametrisedTransversality.RegularZeros
import Canon.Lemmas.Analysis.ParametrisedTransversality.SliceManifold
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Quotients by phase rotations

In a gauge slice the remaining gauge freedom is, up to a discrete group, the rotation of the
spinor part by unit complex numbers.  It is given here by an operator `J` with `J³ = -J`: the
number `c` fixes the kernel of `J` and acts as `re c + im c • J` on its range.  Where `J x ≠ 0` a
functional `ℓ` with `ℓ (J x) = i ℓ x` and `ℓ x ≠ 0` fixes the phase by requiring `ℓ x` to be real
and positive.  So the quotient of the regular zeros of an invariant equation, whose derivative
has kernel of dimension `n + 1`, is a manifold of dimension `n`.

## Main definitions and results

* `ParametrisedTransversality.rotatePhase J c`: the rotation by `c`.
* `ParametrisedTransversality.normalisePhase J ℓ`: the representative with real positive phase.
* `ParametrisedTransversality.finrank_ker_pos_of_invariant`: rotations are in the kernel.
* `ParametrisedTransversality.exists_isManifold_phaseQuotient`: the manifold, with smooth local
  lifts, into which smooth families of zeros map smoothly.
-/

open Set Filter Topology Module Function
open scoped ContDiff Manifold ComplexConjugate

noncomputable section

namespace ParametrisedTransversality

variable {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] {J : X →L[ℝ] X}

/-- The rotation by the complex number `c`: the identity on the kernel of `J`, and
`re c + im c • J` on its range. -/
def rotatePhase (J : X →L[ℝ] X) (c : ℂ) (x : X) : X := x + c.im • J x + (1 - c.re) • J (J x)

/-- The rotation of `x` for which the value of `ℓ` is real and positive; it must not be zero. -/
def normalisePhase (J : X →L[ℝ] X) (ℓ : X →L[ℝ] ℂ) (x : X) : X :=
  rotatePhase J (conj (ℓ x) / (‖ℓ x‖ : ℂ)) x

/-- Rotating twice multiplies the numbers. -/
theorem rotatePhase_rotatePhase (hJ : ∀ x, J (J (J x)) = -J x) (c d : ℂ) (x : X) :
    rotatePhase J c (rotatePhase J d x) = rotatePhase J (c * d) x := by
  simp only [rotatePhase, map_add, map_smul, hJ, map_neg, smul_neg, Complex.mul_re, Complex.mul_im]
  module

/-- Rotating by one changes nothing. -/
theorem rotatePhase_one (x : X) : rotatePhase J 1 x = x := by
  simp [rotatePhase]

/-- A functional complex linear for `J` multiplies by the number. -/
theorem apply_rotatePhase {ℓ : X →L[ℝ] ℂ} (hℓ : ∀ x, ℓ (J x) = Complex.I * ℓ x) (c : ℂ) (x : X) :
    ℓ (rotatePhase J c x) = c * ℓ x := by
  simp only [rotatePhase, map_add, map_smul, hℓ, Complex.real_smul]
  conv_rhs => rw [← Complex.re_add_im c]
  push_cast
  linear_combination (1 - (c.re : ℂ)) * ℓ x * Complex.I_mul_I

/-- Where `J x ≠ 0` some functional complex linear for `J` is not zero at `x`. -/
theorem exists_functional (hJ : ∀ x, J (J (J x)) = -J x) {x : X} (hx : J x ≠ 0) :
    ∃ ℓ : X →L[ℝ] ℂ, (∀ y, ℓ (J y) = Complex.I * ℓ y) ∧ ℓ x ≠ 0 := by
  obtain ⟨f, -, hf⟩ := exists_dual_vector ℝ (J x) (norm_ne_zero_iff.2 hx)
  refine ⟨Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    ((-(f.comp (J.comp J))).prod (-(f.comp J))), fun y => ?_, fun h => ?_⟩
  · apply Complex.ext <;> simp [hJ]
  · have h2 := congrArg Complex.im h
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply] at h2
    simp [hf, hx] at h2

/-- The normalising number has modulus one. -/
theorem norm_phase {z : ℂ} (hz : z ≠ 0) : ‖conj z / (‖z‖ : ℂ)‖ = 1 := by
  rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self]
  simpa using hz

/-- The normalised phase does not depend on the representative. -/
theorem normalisePhase_rotatePhase (hJ : ∀ x, J (J (J x)) = -J x) {ℓ : X →L[ℝ] ℂ}
    (hℓ : ∀ x, ℓ (J x) = Complex.I * ℓ x) {c : ℂ} (hc : ‖c‖ = 1) (x : X) :
    normalisePhase J ℓ (rotatePhase J c x) = normalisePhase J ℓ x := by
  rw [normalisePhase, rotatePhase_rotatePhase hJ, normalisePhase, apply_rotatePhase hℓ]
  congr 1
  have h : conj c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
    simp
  rw [map_mul, norm_mul, hc, one_mul, div_mul_eq_mul_div, mul_right_comm, h, one_mul]

/-- The normalised point has real positive phase. -/
theorem apply_normalisePhase {ℓ : X →L[ℝ] ℂ} (hℓ : ∀ x, ℓ (J x) = Complex.I * ℓ x) {x : X}
    (hx : ℓ x ≠ 0) : ℓ (normalisePhase J ℓ x) = (‖ℓ x‖ : ℂ) := by
  have h : (‖ℓ x‖ : ℂ) ≠ 0 := by simpa using hx
  rw [normalisePhase, apply_rotatePhase hℓ, div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff h]
  ring

/-- A point with real positive phase is normalised. -/
theorem normalisePhase_eq_self (ℓ : X →L[ℝ] ℂ) {x : X} (him : (ℓ x).im = 0)
    (hre : 0 < (ℓ x).re) : normalisePhase J ℓ x = x := by
  have h : ℓ x = ((ℓ x).re : ℂ) := Complex.ext (by simp) (by simp [him])
  rw [normalisePhase, h, Complex.conj_ofReal, Complex.norm_real, Real.norm_of_nonneg hre.le,
    div_self (by exact_mod_cast hre.ne'), rotatePhase_one]

/-- Normalising the phase is smooth where the phase is defined. -/
theorem contDiffAt_normalisePhase (ℓ : X →L[ℝ] ℂ) {x : X} (hx : ℓ x ≠ 0) :
    ContDiffAt ℝ ∞ (normalisePhase J ℓ) x := by
  have hn : ContDiffAt ℝ ∞ (fun y : X => (‖ℓ y‖ : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x (ℓ.contDiff.contDiffAt.norm ℝ hx)
  have hc : ContDiffAt ℝ ∞ (fun y : X => conj (ℓ y) / (‖ℓ y‖ : ℂ)) x :=
    (Complex.conjCLE.contDiff.contDiffAt.comp x ℓ.contDiff.contDiffAt).mul
      (hn.inv (by simpa using hx))
  exact (contDiffAt_id.add ((Complex.imCLM.contDiff.contDiffAt.comp x hc).smul
    J.contDiff.contDiffAt)).add ((contDiffAt_const.sub
      (Complex.reCLM.contDiff.contDiffAt.comp x hc)).smul (J.comp J).contDiff.contDiffAt)

/-- Where an equation is invariant under rotations, the derivative kills `J x`. -/
theorem fderiv_apply_generator {F : X → Z} {x : X} (hF : DifferentiableAt ℝ F x)
    (hrot : ∀ c : ℂ, ‖c‖ = 1 → F (rotatePhase J c x) = 0) : fderiv ℝ F x (J x) = 0 := by
  have hcurve : HasDerivAt (fun t : ℝ => rotatePhase J (Complex.exp (t * Complex.I)) x) (J x)
      0 := by
    have hl : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const Complex.I).comp_ofReal
    have he : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I)) Complex.I 0 := by
      simpa using hl.cexp
    simpa [rotatePhase, Function.comp_def, Pi.add_def] using
      ((hasDerivAt_const (0 : ℝ) x).add
        ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 he).smul_const (J x))).add
        (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 he).const_sub 1).smul_const (J (J x)))
  have h1 : HasDerivAt (fun t : ℝ => F (rotatePhase J (Complex.exp (t * Complex.I)) x))
      (fderiv ℝ F x (J x)) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℝ) ?_ hcurve
    simpa [rotatePhase_one] using hF.hasFDerivAt
  refine h1.unique ((hasDerivAt_const (0 : ℝ) (0 : Z)).congr_of_eventuallyEq ?_)
  exact .of_forall fun t => hrot _ (by simp [Complex.norm_exp])

/-- Where an equation is invariant under rotations which move `x`, the kernel of the derivative
has positive dimension. -/
theorem finrank_ker_pos_of_invariant {F : X → Z} {x : X} (hF : DifferentiableAt ℝ F x)
    (hrot : ∀ c : ℂ, ‖c‖ = 1 → F (rotatePhase J c x) = 0) (hx : J x ≠ 0)
    [FiniteDimensional ℝ (fderiv ℝ F x).ker] : 0 < finrank ℝ (fderiv ℝ F x).ker :=
  Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨J x, fderiv_apply_generator hF hrot⟩, fun h => hx (congrArg Subtype.val h)⟩

variable [CompleteSpace X] [CompleteSpace Z] {M : Type*} [TopologicalSpace M]

/-- **Quotient by phase rotations.**  Let `F` be smooth on an open set `U` of points moved by the
rotations, with zero set `S` invariant under them, and suppose that at each point of `S` the
derivative is onto with kernel of dimension `n + 1`.  Let `q : S → M` be open, continuous and
onto, locally the quotient by rotations, with points of one fibre related nearby by smooth maps.
Then `M` is a smooth manifold of dimension `n` with smooth local lifts to `S`, and smooth
families in `S` map smoothly to it. -/
theorem exists_isManifold_phaseQuotient (hJ : ∀ x, J (J (J x)) = -J x) {n : ℕ} {U : Set X}
    (hU : IsOpen U) {F : X → Z} (hF : ContDiffOn ℝ ∞ F U) (hU₀ : ∀ x ∈ U, J x ≠ 0)
    (hrot : ∀ x ∈ U, F x = 0 → ∀ c : ℂ, ‖c‖ = 1 →
      rotatePhase J c x ∈ U ∧ F (rotatePhase J c x) = 0)
    (hsurj : ∀ x ∈ U, F x = 0 → Surjective (fderiv ℝ F x))
    (hfin : ∀ x ∈ U, F x = 0 → FiniteDimensional ℝ (fderiv ℝ F x).ker)
    (hker : ∀ x ∈ U, F x = 0 → finrank ℝ (fderiv ℝ F x).ker = n + 1)
    (q : {x // x ∈ U ∧ F x = 0} → M) (hq : IsOpenQuotientMap q)
    (hfib : ∀ x : {x // x ∈ U ∧ F x = 0}, ∃ W : Set X, IsOpen W ∧ x.1 ∈ W ∧
      (∀ y : {x // x ∈ U ∧ F x = 0}, y.1 ∈ W → ∀ c : ℂ, ‖c‖ = 1 → rotatePhase J c y.1 ∈ W) ∧
      ∀ y z : {x // x ∈ U ∧ F x = 0}, y.1 ∈ W → z.1 ∈ W →
        (q y = q z ↔ ∃ c : ℂ, ‖c‖ = 1 ∧ z.1 = rotatePhase J c y.1))
    (hdeck : ∀ y z, q y = q z → ∃ T : X → X, ContDiffAt ℝ ∞ T y.1 ∧ T y.1 = z.1 ∧
      ∀ᶠ w : {x // x ∈ U ∧ F x = 0} in 𝓝 y, ∃ h : T w.1 ∈ U ∧ F (T w.1) = 0,
        q ⟨T w.1, h⟩ = q w) :
    ∃ _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M, IsManifold (𝓡 n) ∞ M ∧
      (∀ u : M, ∃ (W : Set M) (σ : M → X), IsOpen W ∧ u ∈ W ∧
        ContMDiffOn (𝓡 n) 𝓘(ℝ, X) ∞ σ W ∧ ∀ v ∈ W, ∃ h, q ⟨σ v, h⟩ = v) ∧
      ∀ (k : ℕ) (V : Set (EuclideanSpace ℝ (Fin k))) (c : EuclideanSpace ℝ (Fin k) → X)
        (f : EuclideanSpace ℝ (Fin k) → M), IsOpen V → ContDiffOn ℝ ∞ c V →
        (∀ p ∈ V, ∃ h, q ⟨c p, h⟩ = f p) → ContMDiffOn (𝓡 k) (𝓡 n) ∞ f V := by
  classical
  choose W hWo hWmem hWrot hWfib using hfib
  choose ℓ hlin hℓ using fun x : {x // x ∈ U ∧ F x = 0} => exists_functional hJ (hU₀ _ x.2.1)
  -- the part of the zero set over which the phase at `i` is defined
  let V : {x // x ∈ U ∧ F x = 0} → Set {x // x ∈ U ∧ F x = 0} :=
    fun i => {y | y.1 ∈ W i ∧ ℓ i y.1 ≠ 0}
  have hVo : ∀ i, IsOpen (V i) := fun i =>
    ((hWo i).preimage continuous_subtype_val).inter (isOpen_ne_fun (by fun_prop) continuous_const)
  have hnorm : ∀ i (y : {x // x ∈ U ∧ F x = 0}), y ∈ V i →
      (normalisePhase J (ℓ i) y.1 ∈ U ∧ F (normalisePhase J (ℓ i) y.1) = 0) ∧
        normalisePhase J (ℓ i) y.1 ∈ W i ∧
        ℓ i (normalisePhase J (ℓ i) y.1) = (‖ℓ i y.1‖ : ℂ) := fun i y hy =>
    ⟨hrot _ y.2.1 y.2.2 _ (norm_phase hy.2), hWrot i y hy.1 _ (norm_phase hy.2),
      apply_normalisePhase (hlin i) hy.2⟩
  have hsame : ∀ i, ∀ y ∈ V i, ∀ z ∈ V i, q y = q z →
      normalisePhase J (ℓ i) z.1 = normalisePhase J (ℓ i) y.1 := by
    intro i y hy z hz h
    obtain ⟨c, hc, hzy⟩ := (hWfib i y z hy.1 hz.1).1 h
    rw [hzy, normalisePhase_rotatePhase hJ (hlin i) hc]
  let s : {x // x ∈ U ∧ F x = 0} → M → X := fun i u =>
    if h : ∃ y ∈ V i, q y = u then normalisePhase J (ℓ i) h.choose.1 else 0
  have hs : ∀ i, ∀ y ∈ V i, s i (q y) = normalisePhase J (ℓ i) y.1 := by
    intro i y hy
    have h : ∃ z ∈ V i, q z = q y := ⟨y, hy, rfl⟩
    simp only [s, dif_pos h]
    exact hsame i y hy _ h.choose_spec.1 h.choose_spec.2.symm
  have hqs : ∀ i, ∀ y (hy : y ∈ V i), q ⟨normalisePhase J (ℓ i) y.1, (hnorm i y hy).1⟩ = q y :=
    fun i y hy => ((hWfib i y ⟨_, (hnorm i y hy).1⟩ hy.1 (hnorm i y hy).2.1).2
      ⟨_, norm_phase hy.2, rfl⟩).symm
  refine (exists_isManifold_of_slices (n := n) (fun i => q '' V i) s
    (fun i => hq.isOpenMap _ (hVo i)) ?_ ?_ ?_ ?_).imp fun cs hd => ?_
  · intro u
    obtain ⟨y, rfl⟩ := hq.surjective u
    exact ⟨y, mem_image_of_mem q ⟨hWmem y, hℓ y⟩⟩
  · -- the slice is embedded
    intro i
    have hmem : ∀ v : q '' V i, s i v ∈ U ∧ F (s i v) = 0 := by
      rintro ⟨_, y, hy, rfl⟩
      rw [hs i y hy]
      exact (hnorm i y hy).1
    have hcs : Continuous fun v : q '' V i => s i v := by
      suffices hco : ContinuousOn (s i) (q '' V i) from
        hco.comp_continuous continuous_subtype_val Subtype.prop
      rintro _ ⟨y, hy, rfl⟩
      refine ContinuousAt.continuousWithinAt ?_
      have hyn : Tendsto (fun z : {x // x ∈ U ∧ F x = 0} => normalisePhase J (ℓ i) z.1) (𝓝 y)
          (𝓝 (normalisePhase J (ℓ i) y.1)) :=
        (contDiffAt_normalisePhase (J := J) (ℓ i) hy.2).continuousAt.tendsto.comp
          continuous_subtype_val.continuousAt
      rw [ContinuousAt, ← hq.map_nhds_eq y, tendsto_map'_iff, hs i y hy]
      refine hyn.congr' ?_
      filter_upwards [(hVo i).mem_nhds hy] with z hz
      exact (hs i z hz).symm
    let back : range (fun v : q '' V i => s i v) → M := fun x => q ⟨x.1, by
      obtain ⟨v, hv⟩ := x.2
      exact hv ▸ hmem v⟩
    have hback : Continuous back :=
      hq.continuous.comp (continuous_subtype_val.subtype_mk _)
    have hbs : ∀ v : q '' V i, back ⟨s i v, mem_range_self v⟩ = v := by
      rintro ⟨_, y, hy, rfl⟩
      refine (congrArg q (Subtype.ext (hs i y hy))).trans (hqs i y hy)
    have hcomp : IsEmbedding fun v : q '' V i => (⟨s i v, mem_range_self v⟩ :
        range fun v : q '' V i => s i v) :=
      IsEmbedding.of_comp (hcs.subtype_mk _) hback (by
        rw [show back ∘ _ = Subtype.val from funext hbs]
        exact IsEmbedding.subtypeVal)
    exact IsEmbedding.subtypeVal.comp hcomp
  · -- the slice is a regular zero set
    intro i
    set lam : X →L[ℝ] ℝ :=
      Complex.imCLM.comp (ℓ i)
    let G : X → Z × ℝ := fun x => (F x, lam x)
    set U' : Set (X) := U ∩ W i ∩ {x | 0 < (ℓ i x).re}
    have hU' : IsOpen U' := (hU.inter (hWo i)).inter
      (isOpen_lt continuous_const (by fun_prop))
    have himage : s i '' (q '' V i) = {x | x ∈ U' ∧ G x = 0} := by
      ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hnorm i y hy
        rw [hs i y hy]
        refine ⟨⟨⟨h1, h3⟩, ?_⟩, Prod.ext h2 ?_⟩
        · show 0 < (ℓ i (normalisePhase J (ℓ i) y.1)).re
          rw [h4]
          simpa using hy.2
        · show (ℓ i (normalisePhase J (ℓ i) y.1)).im = 0
          rw [h4]
          simp
      · rintro ⟨⟨⟨hxU, hxW⟩, hre⟩, hG⟩
        have hF0 : F x = 0 := congrArg Prod.fst hG
        have him : (ℓ i x).im = 0 := congrArg Prod.snd hG
        have hre' : 0 < (ℓ i x).re := hre
        have hxV : (⟨x, hxU, hF0⟩ : {x // x ∈ U ∧ F x = 0}) ∈ V i :=
          ⟨hxW, fun h => by simp [h] at hre'⟩
        exact ⟨_, mem_image_of_mem q hxV, (hs i _ hxV).trans (normalisePhase_eq_self _ him hre')⟩
    rw [himage]
    have hdG : ∀ x ∈ U', fderiv ℝ G x = (fderiv ℝ F x).prod lam := fun x hx =>
      (((hF.contDiffAt (hU.mem_nhds hx.1.1)).differentiableAt (by simp)).hasFDerivAt.prodMk
        lam.hasFDerivAt).fderiv
    -- the generator of rotations
    have hgen : ∀ x ∈ U', F x = 0 →
        fderiv ℝ F x (J x) = 0 ∧ lam (J x) = (ℓ i x).re := fun x hx hx0 =>
      ⟨fderiv_apply_generator ((hF.contDiffAt (hU.mem_nhds hx.1.1)).differentiableAt (by simp))
        fun c hc => (hrot x hx.1.1 hx0 c hc).2, by simp [lam, hlin i]⟩
    refine isBanachSubmanifold_zeros (by simp) hU'
      (((hF.mono fun x hx => hx.1.1).prodMk lam.contDiff.contDiffOn)) ?_ ?_ ?_
    · intro x hx hG
      obtain ⟨hg1, hg2⟩ := hgen x hx (congrArg Prod.fst hG)
      rintro ⟨z, r⟩
      obtain ⟨v, hv⟩ := hsurj x hx.1.1 (congrArg Prod.fst hG) z
      refine ⟨v + ((r - lam v) / (ℓ i x).re) • (J x), ?_⟩
      rw [hdG x hx]
      refine Prod.ext ?_ ?_
      · change fderiv ℝ F x (v + _ • _) = z
        rw [map_add, map_smul, hg1, hv, smul_zero, add_zero]
      · change lam (v + _ • _) = r
        rw [map_add, map_smul, hg2, smul_eq_mul,
          div_mul_cancel₀ _ (show 0 < (ℓ i x).re from hx.2).ne']
        ring
    · intro x hx hG
      have := hfin x hx.1.1 (congrArg Prod.fst hG)
      refine Submodule.finiteDimensional_of_le (S₂ := (fderiv ℝ F x).ker) fun v hv => ?_
      rw [LinearMap.mem_ker, hdG x hx] at hv
      exact congrArg Prod.fst hv
    · intro x hx hG
      have hx0 : F x = 0 := congrArg Prod.fst hG
      have := hfin x hx.1.1 hx0
      obtain ⟨hg1, hg2⟩ := hgen x hx hx0
      let μ : (fderiv ℝ F x).ker →ₗ[ℝ] ℝ :=
        (lam : X →ₗ[ℝ] ℝ).comp (fderiv ℝ F x).ker.subtype
      have hμ : Surjective μ := fun r => ⟨(r / (ℓ i x).re) • ⟨_, hg1⟩, by
        change lam ((r / (ℓ i x).re) • (J x)) = r
        rw [map_smul, hg2, smul_eq_mul, div_mul_cancel₀ _
          (show 0 < (ℓ i x).re from hx.2).ne']⟩
      have hle : (fderiv ℝ G x).ker ≤ (fderiv ℝ F x).ker := fun v hv => by
        rw [LinearMap.mem_ker, hdG x hx] at hv
        exact congrArg Prod.fst hv
      have e : (fderiv ℝ G x).ker ≃ₗ[ℝ] μ.ker :=
        { toFun := fun v => ⟨⟨v.1, hle v.2⟩, by
            have h : fderiv ℝ G x v.1 = 0 := v.2
            have h' := (congrArg (fun L : X →L[ℝ] Z × ℝ => L v.1) (hdG x hx)).symm.trans h
            exact LinearMap.mem_ker.2 (congrArg Prod.snd h')⟩
          map_add' := fun a b => rfl
          map_smul' := fun c a => rfl
          invFun := fun v => ⟨v.1.1, by
            rw [LinearMap.mem_ker, hdG x hx]
            exact Prod.ext v.1.2 v.2⟩
          left_inv := fun v => rfl
          right_inv := fun v => rfl }
      have h1 := μ.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.2 hμ, finrank_top, finrank_self, hker x hx.1.1 hx0] at h1
      rw [e.finrank_eq]
      omega
  · -- transitions
    rintro i j u ⟨⟨y, hy, rfl⟩, ⟨z, hz, hzy⟩⟩
    obtain ⟨T, hT, hTy, hTev⟩ := hdeck _ z ((hqs i y hy).trans hzy.symm)
    refine ⟨fun x => normalisePhase J (ℓ j) (T x), ?_, ?_⟩
    · rw [hs i y hy]
      exact ContDiffAt.comp _ (by rw [hTy]; exact contDiffAt_normalisePhase (J := J) (ℓ j) hz.2) hT
    · rw [← hq.map_nhds_eq y, eventually_map]
      have hn : Tendsto (fun w : {x // x ∈ U ∧ F x = 0} =>
          if h : w ∈ V i then (⟨normalisePhase J (ℓ i) w.1, (hnorm i w h).1⟩ :
            {x // x ∈ U ∧ F x = 0}) else w) (𝓝 y)
          (𝓝 ⟨normalisePhase J (ℓ i) y.1, (hnorm i y hy).1⟩) := by
        rw [tendsto_subtype_rng]
        refine Tendsto.congr' ?_
          ((contDiffAt_normalisePhase (J := J) (ℓ i) hy.2).continuousAt.tendsto.comp
          continuous_subtype_val.continuousAt)
        filter_upwards [(hVo i).mem_nhds hy] with w hw
        rw [dif_pos hw]
        rfl
      have hTW : ∀ᶠ w : {x // x ∈ U ∧ F x = 0} in 𝓝 ⟨normalisePhase J (ℓ i) y.1, (hnorm i y hy).1⟩,
          T w.1 ∈ W j ∧ ℓ j (T w.1) ≠ 0 := by
        have hTc : Tendsto (fun w : {x // x ∈ U ∧ F x = 0} => T w.1)
            (𝓝 ⟨normalisePhase J (ℓ i) y.1, (hnorm i y hy).1⟩) (𝓝 z.1) := by
          have := hT.continuousAt.tendsto
          rw [hTy] at this
          exact this.comp continuous_subtype_val.continuousAt
        exact hTc.eventually (Filter.Eventually.and ((hWo j).mem_nhds hz.1)
          ((isOpen_ne_fun (f := fun w : X => ℓ j w) (by fun_prop) continuous_const).mem_nhds
            hz.2))
      filter_upwards [(hVo i).mem_nhds hy, hn.eventually (hTev.and hTW)] with w hw hw'
      simp only [dif_pos hw] at hw'
      obtain ⟨⟨hmemT, hqT⟩, hTV⟩ := hw'
      have h1 : q w = q ⟨_, hmemT⟩ := (hqs i w hw).symm.trans hqT.symm
      show s j (q w) = _
      rw [hs i w hw, h1]
      exact hs j ⟨_, hmemT⟩ hTV
  · obtain ⟨hcs, hsmooth, hinto⟩ := hd
    refine ⟨hcs, fun u => ?_, fun k O c f hO hc hcf p hp => ?_⟩
    · obtain ⟨y, rfl⟩ := hq.surjective u
      refine ⟨q '' V y, s y, hq.isOpenMap _ (hVo y), mem_image_of_mem q ⟨hWmem y, hℓ y⟩,
        fun v hv => (hsmooth y v hv).contMDiffWithinAt, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      rw [hs y z hz]
      exact ⟨(hnorm y z hz).1, hqs y z hz⟩
    · choose h hqc using hcf
      set y : {x // x ∈ U ∧ F x = 0} := ⟨c p, h p hp⟩
      have hnear : ∀ᶠ x in 𝓝 p, x ∈ O ∧ c x ∈ W y ∧ ℓ y (c x) ≠ 0 := by
        have hca := (hc.continuousOn.continuousAt (hO.mem_nhds hp))
        filter_upwards [hO.mem_nhds hp, hca.preimage_mem_nhds ((hWo y).mem_nhds (hWmem y)),
          hca.preimage_mem_nhds ((isOpen_ne_fun (ℓ y).continuous continuous_const).mem_nhds (hℓ y))]
          with x h1 h2 h3 using ⟨h1, h2, h3⟩
      have hfc : ContinuousAt f p := by
        refine (ContinuousOn.continuousAt ?_ (hO.mem_nhds hp))
        rw [continuousOn_iff_continuous_domRestrict]
        have h1 : Continuous fun x : O => (⟨c x, h x x.2⟩ : {x // x ∈ U ∧ F x = 0}) :=
          (hc.continuousOn.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
        exact (hq.continuous.comp h1).congr fun x => hqc x x.2
      refine (hinto k f p y ⟨y, ⟨hWmem y, hℓ y⟩, hqc p hp⟩ hfc ?_).contMDiffWithinAt
      refine ((contDiffAt_normalisePhase (J := J) (ℓ y) (hℓ y)).comp p
        (hc.contDiffAt (hO.mem_nhds hp))).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with x ⟨hxO, hxV⟩
      rw [Function.comp_apply, ← hqc x hxO]
      exact hs y ⟨c x, h x hxO⟩ hxV

end ParametrisedTransversality
