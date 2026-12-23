/-
Tests of the ring of germs of smooth functions at a point and of its maximal ideal.
-/
import Canon.Geometry.Manifold.Jet.Basic
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

noncomputable section

namespace SmoothGermSanity

open Filter Topology smoothGermAt
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-! ### Germs of smooth functions -/

/-- The germ at `x` of a real function that is smooth at every point near `x`. -/
def germOf (x : M) (φ : M → ℝ) (hφ : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ φ z) : smoothGermAt I x :=
  ⟨(φ : Germ (𝓝 x) ℝ), φ, hφ, rfl⟩

/-- Every element of the ring of germs is the germ of a function smooth near the point. -/
theorem exists_eq_germOf {x : M} (g : smoothGermAt I x) :
    ∃ (φ : M → ℝ) (hφ : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ φ z), g = germOf x φ hφ := by
  obtain ⟨_, φ, hφ, rfl⟩ := g
  exact ⟨φ, hφ, rfl⟩

/-- Two functions smooth near `x` have the same germ exactly when they agree on a neighbourhood
of `x`. -/
theorem germOf_eq_germOf_iff {x : M} {φ ψ : M → ℝ}
    (hφ : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ φ z) (hψ : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ ψ z) :
    germOf x φ hφ = germOf x ψ hψ ↔ ∀ᶠ z in 𝓝 x, φ z = ψ z := by
  rw [Subtype.ext_iff]
  exact Germ.coe_eq

/-- The value at `x` of the germ of `φ` is `φ x`. -/
theorem eval_germOf (x : M) (φ : M → ℝ) (hφ : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ φ z) :
    eval I x (germOf x φ hφ) = φ x :=
  rfl

/-- Sums and products of germs are the germs of the pointwise sums and products. -/
theorem germOf_add_mul {x : M} {φ ψ : M → ℝ}
    (hφ : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ φ z) (hψ : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ ψ z) :
    germOf x φ hφ + germOf x ψ hψ =
        germOf x (φ + ψ) ((hφ.and hψ).mono fun _ h => h.1.add h.2) ∧
      germOf x φ hφ * germOf x ψ hψ =
        germOf x (φ * ψ) ((hφ.and hψ).mono fun _ h => h.1.mul h.2) :=
  ⟨rfl, rfl⟩

/-- The real number `c` acts on germs as the germ of the constant function `c`. -/
theorem algebraMap_eq_germOf (x : M) (c : ℝ) :
    algebraMap ℝ (smoothGermAt I x) c =
      germOf x (fun _ => c) (.of_forall fun _ => contMDiffAt_const) :=
  rfl

/-- The germ at `0` of the absolute value is not the germ of a function smooth near `0`: germs of
merely continuous functions are not in the ring. -/
theorem abs_notMem_smoothGermAt :
    ((fun t : ℝ => |t|) : Germ (𝓝 (0 : ℝ)) ℝ) ∉ smoothGermAt 𝓘(ℝ) (0 : ℝ) := by
  rintro ⟨φ, hφ, h⟩
  have hd : DifferentiableAt ℝ φ 0 :=
    (contMDiffAt_iff_contDiffAt.1 hφ.self_of_nhds).differentiableAt (by simp)
  exact not_differentiableAt_abs_zero (hd.congr_of_eventuallyEq (Germ.coe_eq.1 h).symm)

/-! ### The maximal ideal -/

/-- The germ of `φ` lies in the maximal ideal exactly when `φ` takes the value `0` at the
point. -/
theorem germOf_mem_maximalIdeal_iff (x : M) (φ : M → ℝ)
    (hφ : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ φ z) :
    germOf x φ hφ ∈ maximalIdeal I x ↔ φ x = 0 := by
  rw [maximalIdeal, RingHom.mem_ker, eval_germOf]

/-- Evaluation at the point is onto the real numbers. -/
theorem eval_surjective (x : M) : Function.Surjective (eval I x) := fun c =>
  ⟨germOf x (fun _ => c) (.of_forall fun _ => contMDiffAt_const), rfl⟩

/-- The ideal of germs vanishing at the point is a maximal ideal. -/
theorem isMaximal_maximalIdeal (x : M) : (maximalIdeal I x).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective (eval I x) (eval_surjective x)

/-- The quotient of the ring of germs by its maximal ideal is the field of real numbers. -/
theorem nonempty_quotient_maximalIdeal_ringEquiv (x : M) :
    Nonempty ((smoothGermAt I x ⧸ maximalIdeal I x) ≃+* ℝ) :=
  ⟨RingHom.quotientKerEquivOfSurjective (eval_surjective x)⟩

/-- A germ is invertible in the ring of germs exactly when its value at the point is not zero. -/
theorem isUnit_iff_eval_ne_zero {x : M} (g : smoothGermAt I x) : IsUnit g ↔ eval I x g ≠ 0 := by
  constructor
  · intro hg
    exact (hg.map (eval I x)).ne_zero
  · obtain ⟨φ, hφ, rfl⟩ := exists_eq_germOf g
    intro h0
    rw [eval_germOf] at h0
    have hne : ∀ᶠ z in 𝓝 x, φ z ≠ 0 := hφ.self_of_nhds.continuousAt.eventually_ne h0
    have hinv : ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => (φ y)⁻¹) z :=
      (hφ.and hne).mono fun z h => h.1.inv₀ h.2
    refine IsUnit.of_mul_eq_one (germOf x (fun y => (φ y)⁻¹) hinv) ?_
    refine Subtype.ext (Germ.coe_eq.2 (hne.mono fun z hz => ?_))
    exact mul_inv_cancel₀ hz

/-- The maximal ideal consists of the germs that are not invertible. -/
theorem mem_maximalIdeal_iff_not_isUnit {x : M} (g : smoothGermAt I x) :
    g ∈ maximalIdeal I x ↔ ¬ IsUnit g := by
  rw [isUnit_iff_eval_ne_zero, not_not, maximalIdeal, RingHom.mem_ker]

/-- The ring of germs of smooth functions at a point is a local ring. -/
theorem isLocalRing_smoothGermAt (x : M) : IsLocalRing (smoothGermAt I x) := by
  have : Nontrivial (smoothGermAt I x) :=
    ⟨⟨0, 1, fun h => zero_ne_one ((map_zero (eval I x)).symm.trans
      ((congrArg (eval I x) h).trans (map_one (eval I x))))⟩⟩
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  rw [mem_nonunits_iff, ← mem_maximalIdeal_iff_not_isUnit] at ha hb ⊢
  exact (maximalIdeal I x).add_mem ha hb

/-- The ideal of germs vanishing at the point is the only maximal ideal of the ring of germs. -/
theorem eq_maximalIdeal_of_isMaximal {x : M} (J : Ideal (smoothGermAt I x)) (hJ : J.IsMaximal) :
    J = maximalIdeal I x := by
  have := isLocalRing_smoothGermAt (I := I) x
  rw [IsLocalRing.eq_maximalIdeal hJ]
  ext g
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_maximalIdeal_iff_not_isUnit]

/-! ### On the real line -/

/-- The germ at `0` of the identity function of the real line lies in the maximal ideal. -/
theorem id_mem_maximalIdeal_zero :
    (⟨((id : ℝ → ℝ) : Germ (𝓝 (0 : ℝ)) ℝ), id, .of_forall fun _ => contMDiffAt_id, rfl⟩ :
      smoothGermAt 𝓘(ℝ) (0 : ℝ)) ∈ maximalIdeal 𝓘(ℝ) (0 : ℝ) :=
  (germOf_mem_maximalIdeal_iff (0 : ℝ) id (.of_forall fun _ => contMDiffAt_id)).2 rfl

/-- The germ at `1` of the identity function of the real line does not lie in the maximal ideal:
its value there is `1`. -/
theorem id_notMem_maximalIdeal_one :
    (⟨((id : ℝ → ℝ) : Germ (𝓝 (1 : ℝ)) ℝ), id, .of_forall fun _ => contMDiffAt_id, rfl⟩ :
      smoothGermAt 𝓘(ℝ) (1 : ℝ)) ∉ maximalIdeal 𝓘(ℝ) (1 : ℝ) := fun h =>
  one_ne_zero ((germOf_mem_maximalIdeal_iff (1 : ℝ) id (.of_forall fun _ => contMDiffAt_id)).1 h)

/-- The unit germ never lies in the maximal ideal. -/
theorem one_notMem_maximalIdeal (x : M) : (1 : smoothGermAt I x) ∉ maximalIdeal I x := fun h =>
  (isMaximal_maximalIdeal x).ne_top ((Ideal.eq_top_iff_one _).2 h)

/-- The germ at `0` of the identity function of the real line is not the zero germ, although its
value at `0` is `0`: the maximal ideal is not the zero ideal. -/
theorem maximalIdeal_zero_ne_bot : maximalIdeal 𝓘(ℝ) (0 : ℝ) ≠ ⊥ := by
  intro h
  have hmem := id_mem_maximalIdeal_zero
  rw [h, Ideal.mem_bot, Subtype.ext_iff] at hmem
  have hev : ∀ᶠ t : ℝ in 𝓝 0, id t = 0 := Germ.coe_eq.1 hmem
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have h2 : id (ε / 2) = 0 :=
    hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith)
  simp only [id] at h2
  linarith

/-- On the real line, the germs of the maximal ideal at `0` are exactly the germs of the functions
that are smooth near `0`, in the sense of calculus, and take the value `0` at `0`.  So the germ of
the absolute value, which vanishes at `0` and is only continuous, is not a germ of the maximal
ideal. -/
theorem exists_mem_maximalIdeal_coe_eq_iff (γ : Germ (𝓝 (0 : ℝ)) ℝ) :
    (∃ g ∈ maximalIdeal 𝓘(ℝ) (0 : ℝ), (g : Germ (𝓝 (0 : ℝ)) ℝ) = γ) ↔
      ∃ φ : ℝ → ℝ, (∀ᶠ z in 𝓝 (0 : ℝ), ContDiffAt ℝ ∞ φ z) ∧ φ 0 = 0 ∧
        (φ : Germ (𝓝 (0 : ℝ)) ℝ) = γ := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨φ, hφ, rfl⟩ := exists_eq_germOf g
    exact ⟨φ, hφ.mono fun z hz => contMDiffAt_iff_contDiffAt.1 hz,
      (germOf_mem_maximalIdeal_iff (0 : ℝ) φ hφ).1 hg, rfl⟩
  · rintro ⟨φ, hφ, h0, rfl⟩
    have hφ' : ∀ᶠ z in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ φ z :=
      hφ.mono fun z hz => contMDiffAt_iff_contDiffAt.2 hz
    exact ⟨germOf (0 : ℝ) φ hφ', (germOf_mem_maximalIdeal_iff (0 : ℝ) φ hφ').2 h0, rfl⟩

end SmoothGermSanity

end

noncomputable section

namespace SmoothGermSanity

open Filter Topology smoothGermAt
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P]
  [ChartedSpace H'' P]

/-! ### The induced map on truncated germ algebras -/

/-- The composite of a function smooth near `y = f x` with a map `f` smooth near `x` is
smooth near `x`. -/
theorem eventually_contMDiffAt_comp {x : M} {y : N} {f : M → N}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z) (hxy : f x = y) {g : N → ℝ}
    (hg : ∀ᶠ z in 𝓝 y, ContMDiffAt I' 𝓘(ℝ) ∞ g z) :
    ∀ᶠ z in 𝓝 x, ContMDiffAt I 𝓘(ℝ) ∞ (g ∘ f) z :=
  (hf.and ((hxy ▸ hf.self_of_nhds.continuousAt : Tendsto f (𝓝 x) (𝓝 y)).eventually hg)).mono
    fun z h => h.2.comp z h.1

/-- The induced map sends the class of the germ of `g` at `y` to the class of the germ of
`g ∘ f` at `x`. -/
theorem truncatedPullback_mk_germOf (k : ℕ) {x : M} {y : N} {f : M → N}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z) (hxy : f x = y) (g : N → ℝ)
    (hg : ∀ᶠ z in 𝓝 y, ContMDiffAt I' 𝓘(ℝ) ∞ g z) :
    truncatedPullback k hf hxy (Ideal.Quotient.mk _ (germOf y g hg)) =
      Ideal.Quotient.mk _ (germOf x (g ∘ f) (eventually_contMDiffAt_comp hf hxy hg)) :=
  rfl

/-- The induced map is a map of real algebras: it fixes the classes of the constants. -/
theorem truncatedPullback_algebraMap (k : ℕ) {x : M} {y : N} {f : M → N}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z) (hxy : f x = y) (c : ℝ) :
    truncatedPullback k hf hxy (Ideal.Quotient.mk _ (algebraMap ℝ (smoothGermAt I' y) c)) =
      Ideal.Quotient.mk _ (algebraMap ℝ (smoothGermAt I x) c) :=
  rfl

/-- The induced map carries the classes of the germs vanishing at `y` to classes of germs
vanishing at `x`: it is a map of local algebras. -/
theorem truncatedPullback_mk_mem_map_maximalIdeal (k : ℕ) {x : M} {y : N} {f : M → N}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z) (hxy : f x = y) {g : smoothGermAt I' y}
    (hg : g ∈ maximalIdeal I' y) :
    truncatedPullback k hf hxy (Ideal.Quotient.mk _ g) ∈
      (maximalIdeal I x).map (Ideal.Quotient.mk (maximalIdeal I x ^ (k + 1))) := by
  obtain ⟨φ, hφ, rfl⟩ := exists_eq_germOf g
  rw [truncatedPullback_mk_germOf]
  refine Ideal.mem_map_of_mem _ ((germOf_mem_maximalIdeal_iff x _ _).2 ?_)
  rw [Function.comp_apply, hxy]
  exact (germOf_mem_maximalIdeal_iff y φ hφ).1 hg

/-- The identity map induces the identity of the truncated germ algebra. -/
theorem truncatedPullback_id (k : ℕ) (x : M) :
    truncatedPullback (I := I) (I' := I) k (f := id) (.of_forall fun _ => contMDiffAt_id)
      (rfl : id x = x) = RingHom.id _ := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun g => ?_)
  obtain ⟨φ, hφ, rfl⟩ := exists_eq_germOf g
  rfl

/-- The induced map of a composite `g ∘ f` is the induced map of `g` followed by that of `f`. -/
theorem truncatedPullback_comp (k : ℕ) {x : M} {y : N} {z : P} {f : M → N} {g : N → P}
    (hf : ∀ᶠ w in 𝓝 x, ContMDiffAt I I' ∞ f w) (hg : ∀ᶠ w in 𝓝 y, ContMDiffAt I' I'' ∞ g w)
    (hgf : ∀ᶠ w in 𝓝 x, ContMDiffAt I I'' ∞ (g ∘ f) w) (hxy : f x = y) (hyz : g y = z) :
    truncatedPullback k hgf (show (g ∘ f) x = z by rw [Function.comp_apply, hxy, hyz]) =
      (truncatedPullback k hf hxy).comp (truncatedPullback k hg hyz) := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun u => ?_)
  obtain ⟨φ, hφ, rfl⟩ := exists_eq_germOf u
  rfl

/-- The induced map depends only on the germ of `f` at `x`: two maps that agree near `x` induce
the same map. -/
theorem truncatedPullback_congr (k : ℕ) {x : M} {y : N} {f f' : M → N}
    (hf : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f z) (hf' : ∀ᶠ z in 𝓝 x, ContMDiffAt I I' ∞ f' z)
    (hxy : f x = y) (h : ∀ᶠ z in 𝓝 x, f z = f' z) :
    truncatedPullback k hf hxy = truncatedPullback k hf' (h.self_of_nhds ▸ hxy) := by
  refine Ideal.Quotient.ringHom_ext (RingHom.ext fun u => ?_)
  obtain ⟨φ, hφ, rfl⟩ := exists_eq_germOf u
  refine congrArg (Ideal.Quotient.mk _) (Subtype.ext (Germ.coe_eq.2 (h.mono fun z hz => ?_)))
  simp only [Function.comp_apply, hz]

/-! ### On the real line: first order -/

/-- The coordinate function of the real line, as a germ at `0`. -/
def coordGerm : smoothGermAt 𝓘(ℝ) (0 : ℝ) :=
  germOf (0 : ℝ) id (.of_forall fun _ => contMDiffAt_id)

/-- The derivative at `0` of a germ at `0` of a function of the real line. -/
def germDeriv (g : smoothGermAt 𝓘(ℝ) (0 : ℝ)) : ℝ :=
  Germ.liftOn g.1 (fun φ => deriv φ 0) fun _ _ h => h.deriv_eq

/-- A function that is smooth near `0` is differentiable at `0`. -/
theorem differentiableAt_zero_of_eventually {φ : ℝ → ℝ}
    (hφ : ∀ᶠ z in 𝓝 (0 : ℝ), ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ φ z) : DifferentiableAt ℝ φ 0 :=
  (contMDiffAt_iff_contDiffAt.1 hφ.self_of_nhds).differentiableAt (by simp)

/-- The derivative at `0` vanishes on the square of the maximal ideal (Leibniz rule). -/
theorem germDeriv_eq_zero_of_mem_sq {g : smoothGermAt 𝓘(ℝ) (0 : ℝ)}
    (hg : g ∈ maximalIdeal 𝓘(ℝ) (0 : ℝ) ^ 2) : germDeriv g = 0 := by
  rw [pow_two] at hg
  refine Submodule.smul_induction_on hg (fun a ha b hb => ?_) fun a b ha hb => ?_
  · obtain ⟨φ, hφ, rfl⟩ := exists_eq_germOf a
    obtain ⟨ψ, hψ, rfl⟩ := exists_eq_germOf b
    have h1 := (germOf_mem_maximalIdeal_iff (0 : ℝ) φ hφ).1 ha
    have h2 := (germOf_mem_maximalIdeal_iff (0 : ℝ) ψ hψ).1 hb
    have hd := HasDerivAt.mul (differentiableAt_zero_of_eventually hφ).hasDerivAt
      (differentiableAt_zero_of_eventually hψ).hasDerivAt
    rw [h1, h2, mul_zero, zero_mul, add_zero] at hd
    exact hd.deriv
  · obtain ⟨φ, hφ, rfl⟩ := exists_eq_germOf a
    obtain ⟨ψ, hψ, rfl⟩ := exists_eq_germOf b
    have hd := HasDerivAt.add (differentiableAt_zero_of_eventually hφ).hasDerivAt
      (differentiableAt_zero_of_eventually hψ).hasDerivAt
    have ha' : deriv φ 0 = 0 := ha
    have hb' : deriv ψ 0 = 0 := hb
    rw [ha', hb', add_zero] at hd
    exact hd.deriv

/-- The coordinate function of the line is not in the square of the maximal ideal at `0`: its
derivative there is `1`. -/
theorem coordGerm_notMem_sq : coordGerm ∉ maximalIdeal 𝓘(ℝ) (0 : ℝ) ^ 2 := fun h => by
  have h0 : deriv (id : ℝ → ℝ) 0 = 0 := germDeriv_eq_zero_of_mem_sq h
  rw [deriv_id] at h0
  exact one_ne_zero h0

/-- To first order the identity of the line keeps the class of the coordinate function, which is
not zero: the quotient by `m²` remembers first derivatives. -/
theorem truncatedPullback_one_id_coordGerm :
    truncatedPullback (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) 1 (f := id) (x := (0 : ℝ))
      (.of_forall fun _ => contMDiffAt_id) rfl (Ideal.Quotient.mk _ coordGerm) ≠ 0 := by
  rw [truncatedPullback_id]
  exact fun h => coordGerm_notMem_sq (Ideal.Quotient.eq_zero_iff_mem.1 h)

/-- To first order the map `t ↦ t²` of the line, whose derivative at `0` vanishes, kills the class
of the coordinate function at `0`; so it induces another map than the identity does. -/
theorem truncatedPullback_one_sq_coordGerm :
    truncatedPullback (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) 1 (f := fun t : ℝ => t ^ 2) (x := (0 : ℝ))
      (y := (0 : ℝ)) (.of_forall fun _ => (contMDiff_id.pow 2).contMDiffAt) (by norm_num)
      (Ideal.Quotient.mk _ coordGerm) = 0 := by
  refine Ideal.Quotient.eq_zero_iff_mem.2 ?_
  have hsq : pullback (I := 𝓘(ℝ)) (I' := 𝓘(ℝ)) (f := fun t : ℝ => t ^ 2) (x := (0 : ℝ))
      (y := (0 : ℝ)) (.of_forall fun _ => (contMDiff_id.pow 2).contMDiffAt) (by norm_num)
      coordGerm = coordGerm * coordGerm :=
    Subtype.ext (Germ.coe_eq.2 (.of_forall fun t => pow_two t))
  rw [hsq, pow_two]
  exact Ideal.mul_mem_mul id_mem_maximalIdeal_zero id_mem_maximalIdeal_zero

end SmoothGermSanity

end
