import Canon.AlgebraicTopology.Spectrum.Equivariant.MahowaldInvariant.C2Stem
import Canon.AlgebraicTopology.Spectrum.Equivariant.MahowaldInvariant.Monoid
import Canon.Lemmas.Brouwer.OnePoint
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Compactification.OnePoint.Sphere

/-!
# The Euler class of the sign representation

The cofibre sequence `C₂₊ → S⁰ → S^σ` gives an exact sequence that links restriction and the Euler
class `a_σ`: a class of `π_★^{C₂}(S⁰)` is a multiple of `a_σ` exactly if its underlying map is
stably null-homotopic. Here this is proved by hand, from a null-homotopy of the underlying map and
its conjugate under the involution.

## Main results

* `ComplementaryLemmas.C2SphereMap.exists_eq_mul_eulerClass_iff`: the exact sequence.
* `ComplementaryLemmas.C2SphereMap.not_null_of_mem_mahowaldInvariant`: Mahowald invariants with respect
  to `a_σ` are stably essential.
* `ComplementaryLemmas.C2SphereMap.one_mem_mahowaldInvariant`: the unit is an invariant of itself.
-/

open OnePoint Topology ComplementaryLemmas SignSphere unitInterval
open Filter hiding join

noncomputable section

namespace ComplementaryLemmas.SignSphere

variable {p q m n : ℕ}

/-- The function `t² / (1 + t²)` on the circle `ℝ ∪ {∞}`, with the value `1` at `∞`. -/
def height : C(OnePoint ℝ, I) where
  toFun t := t.elim 1 fun t => ⟨1 - (1 + t ^ 2)⁻¹, sub_nonneg.2 (inv_le_one_of_one_le₀
    (by nlinarith [sq_nonneg t])), sub_le_self _ (by positivity)⟩
  continuous_toFun := by
    refine (OnePoint.continuous_iff _).2 ⟨?_, ?_⟩
    · rw [coclosedCompact_eq_cocompact, nhds_subtype_eq_comap, tendsto_comap_iff]
      have h : Tendsto (fun t : ℝ => 1 - (1 + t ^ 2)⁻¹) (cocompact ℝ) (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _
          (((tendsto_pow_atTop two_ne_zero).comp (tendsto_norm_cocompact_atTop (E := ℝ))).congr
            fun t => by simp)))
      rw [sub_zero] at h
      exact h
    · exact Continuous.subtype_mk (continuous_const.sub ((continuous_const.add
        (continuous_pow 2)).inv₀ fun t => (by positivity : (1 + t ^ 2 : ℝ) ≠ 0))) _

/-- The function `t / (1 + t²)` on the circle `ℝ ∪ {∞}`, with the value `0` at `∞`. -/
def side : C(OnePoint ℝ, ℝ) where
  toFun t := t.elim 0 fun t => t / (1 + t ^ 2)
  continuous_toFun := by
    refine (OnePoint.continuous_iff _).2 ⟨?_, ?_⟩
    · rw [coclosedCompact_eq_cocompact]
      have h : Tendsto (fun t : ℝ => |t|⁻¹) (cocompact ℝ) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_norm_cocompact_atTop (E := ℝ))
      refine squeeze_zero_norm (fun t => ?_) h
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · change ‖t / (1 + t ^ 2)‖ ≤ _
        have := abs_pos.2 ht
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2),
          div_le_iff₀ (by positivity), ← sq_abs t]
        field_simp
        nlinarith
    · exact continuous_id.div (continuous_const.add (continuous_pow 2)) fun t => by positivity

/-- The coordinates of `p + (q + 1)σ`, the new sign coordinate last in the product. -/
def consHomeomorph (p q : ℕ) :
    ((Fin p → ℝ) × (Fin q → ℝ)) × ℝ ≃ₜ (Fin p → ℝ) × (Fin (q + 1) → ℝ) where
  toFun v := (v.1.1, Fin.cons v.2 v.1.2)
  invFun v := ((v.1, Fin.tail v.2), v.2 0)
  left_inv v := by simp
  right_inv v := by simp
  continuous_toFun := by
    refine (continuous_fst.comp continuous_fst).prodMk (continuous_pi fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i
    · exact continuous_snd
    · exact (continuous_apply i).comp (continuous_snd.comp continuous_fst)
  continuous_invFun := (continuous_fst.prodMk (continuous_pi fun i => (continuous_apply i.succ).comp
    continuous_snd)).prodMk ((continuous_apply 0).comp continuous_snd)

/-- The inclusion `a_σ ∧ id : S^{p+qσ} → S^{p+(q+1)σ}`. -/
def eulerInclusion (p q : ℕ) : C(SignSphere p q, SignSphere p (q + 1)) :=
  (join (consHomeomorph p q)).comp ((ContinuousMap.id _).prodMk (.const _ ((0 : ℝ) : OnePoint ℝ)))

/-- `a_σ ∧ id` is a based `C₂`-map. -/
theorem isEquivariant_eulerInclusion (p q : ℕ) : IsEquivariant (eulerInclusion p q) := by
  refine ⟨rfl, fun z => ?_⟩
  induction z using OnePoint.rec with
  | infty => rfl
  | coe v =>
    refine congrArg OnePoint.some (Prod.ext rfl (funext fun i => ?_))
    refine Fin.cases ?_ (fun i => ?_) i
    · exact neg_zero.symm
    · rfl

/-- `a_σ ∧ id` is a suspension of `a_σ`. -/
theorem stabilize_eulerInclusion (p q : ℕ) :
    stabilize (eulerInclusion p q) = stabilize C2SphereMap.eulerClass.map := by
  refine Prod.ext (congrArg Multiplicative.ofAdd (Prod.ext (by simp [C2SphereMap.eulerClass])
    (by simp [C2SphereMap.eulerClass]))) (funext fun z => ?_)
  induction z using OnePoint.rec with
  | infty => rfl
  | coe v =>
    refine congrArg OnePoint.some (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · change splice p (v.1 ∘ Fin.val : Fin p → ℝ) v.1 i = v.1 i
      simp only [splice]
      split_ifs with h
      · rfl
      · exact congrArg v.1 (by omega)
    · change splice q (Fin.cons 0 (v.2 ∘ Fin.val : Fin q → ℝ) : Fin (q + 1) → ℝ) v.2 i =
        splice 0 (0 : Fin 1 → ℝ) v.2 i
      simp only [splice]
      rcases i with _ | i
      · simp
      · rw [dif_neg (by omega : ¬ i + 1 < 1)]
        split_ifs with h
        · rfl
        · exact congrArg v.2 (by omega)

/-- The involution is continuous. -/
theorem continuous_flip : Continuous (flip : SignSphere p q → SignSphere p q) :=
  ((Homeomorph.refl _).prodCongr (Homeomorph.neg _)).onePointCongr.continuous

/-- The involution is its own inverse. -/
theorem flip_flip (z : SignSphere p q) : flip (flip z) = z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe v => exact congrArg OnePoint.some (Prod.ext rfl (neg_neg _))

/-- The height of `0` is `0`. -/
theorem height_zero : height ((0 : ℝ) : OnePoint ℝ) = 0 :=
  Subtype.ext (show 1 - (1 + (0 : ℝ) ^ 2)⁻¹ = 0 by norm_num)

/-- The height is even. -/
theorem height_neg (t : ℝ) : height ((-t : ℝ) : OnePoint ℝ) = height (t : OnePoint ℝ) :=
  Subtype.ext (show 1 - (1 + (-t) ^ 2)⁻¹ = 1 - (1 + t ^ 2)⁻¹ by rw [neg_sq])

/-- The sign of `side t` is that of `t`. -/
theorem side_nonneg_iff (t : ℝ) : 0 ≤ side (t : OnePoint ℝ) ↔ 0 ≤ t := by
  change 0 ≤ t / (1 + t ^ 2) ↔ 0 ≤ t
  rw [le_div_iff₀ (by positivity), zero_mul]

/-- A based `C₂`-map whose underlying map is null-homotopic extends along `a_σ`. -/
theorem exists_comp_eulerInclusion {f : C(SignSphere p q, SignSphere m n)} (hf : IsEquivariant f)
    (h : f.HomotopicWith (.const _ ∞) fun g => g ∞ = ∞) :
    ∃ g : C(SignSphere p (q + 1), SignSphere m n), IsEquivariant g ∧
      g.comp (eulerInclusion p q) = f := by
  obtain ⟨H⟩ := h
  have hb (t : I) : H (t, ∞) = ∞ := H.prop t
  have h₀ (a : SignSphere p q) : H (0, a) = flip (H (0, flip a)) := by
    rw [H.apply_zero, H.apply_zero, hf.2, flip_flip]
  let G : C(SignSphere p q × OnePoint ℝ, SignSphere m n) :=
    ⟨fun z => if 0 ≤ side z.2 then H (height z.2, z.1) else flip (H (height z.2, flip z.1)), by
      refine Continuous.if_le (H.continuous.comp ((height.continuous.comp continuous_snd).prodMk
        continuous_fst)) (continuous_flip.comp (H.continuous.comp ((height.continuous.comp
          continuous_snd).prodMk (continuous_flip.comp continuous_fst)))) continuous_const
            (side.continuous.comp continuous_snd) ?_
      rintro ⟨a, t⟩ ht
      induction t using OnePoint.rec with
      | infty => exact (H.apply_one a).trans (congrArg flip (H.apply_one (flip a))).symm
      | coe t =>
        obtain rfl : t = 0 := by
          have := (div_eq_zero_iff.1 (show t / (1 + t ^ 2) = 0 from ht.symm)).resolve_right
            (by positivity)
          exact this
        simpa only [Function.comp_apply, height_zero] using h₀ a⟩
  have hG : Function.FactorsThrough G (join (consHomeomorph p q)) := by
    refine factorsThrough_join _ _ ∞ (fun t => ?_) fun a => ?_
    · change (if _ then H (height t, ∞) else flip (H (height t, ∞))) = _
      rw [hb]
      exact ite_self _
    · exact (if_pos le_rfl).trans (H.apply_one a)
  have hlift (z) : (isQuotientMap_join (consHomeomorph p q)).lift G hG
      (join (consHomeomorph p q) z) = G z :=
    congrArg (fun f : C(_, SignSphere m n) => f z) ((isQuotientMap_join _).lift_comp G hG)
  refine ⟨(isQuotientMap_join (consHomeomorph p q)).lift G hG,
    ⟨(hlift (∞, ∞)).trans ((if_pos le_rfl).trans (hb _)), fun z => ?_⟩, ?_⟩
  · obtain ⟨⟨a, t⟩, rfl⟩ := join_surjective (consHomeomorph p q) z
    have hz : flip (join (consHomeomorph p q) (a, t)) =
        join (consHomeomorph p q) (flip a, OnePoint.map Neg.neg t) := by
      induction a using OnePoint.rec with
      | infty => rfl
      | coe a =>
        induction t using OnePoint.rec with
        | infty => rfl
        | coe t =>
          refine congrArg OnePoint.some (Prod.ext rfl (funext fun i => ?_))
          refine Fin.cases ?_ (fun i => ?_) i <;> rfl
    rw [hz, hlift, hlift]
    induction t using OnePoint.rec with
    | infty => exact (if_pos le_rfl).trans ((H.apply_one _).trans
        (congrArg flip ((if_pos le_rfl).trans (H.apply_one a))).symm)
    | coe t =>
      change (if 0 ≤ side ((-t : ℝ) : OnePoint ℝ) then H (height ((-t : ℝ) : OnePoint ℝ), flip a)
        else flip (H (height ((-t : ℝ) : OnePoint ℝ), flip (flip a)))) =
          flip (if 0 ≤ side (t : OnePoint ℝ) then H (height (t : OnePoint ℝ), a)
            else flip (H (height (t : OnePoint ℝ), flip a)))
      simp only [side_nonneg_iff, height_neg, flip_flip]
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [if_pos (by linarith), if_neg (by linarith), flip_flip]
      · rw [if_pos (by simp), if_pos le_rfl, height_zero, h₀ a, flip_flip]
      · rw [if_neg (by linarith), if_pos ht.le]
  · refine ContinuousMap.ext fun a => (hlift (a, ((0 : ℝ) : OnePoint ℝ))).trans ?_
    change (if 0 ≤ side ((0 : ℝ) : OnePoint ℝ) then H (height ((0 : ℝ) : OnePoint ℝ), a)
      else flip (H (height ((0 : ℝ) : OnePoint ℝ), flip a))) = f a
    rw [if_pos ((side_nonneg_iff 0).2 le_rfl), height_zero, H.apply_zero]

/-- `a_σ ∧ id` is null-homotopic, not equivariantly. -/
theorem homotopicWith_eulerInclusion (p q : ℕ) :
    (eulerInclusion p q).HomotopicWith (.const _ ∞) fun g => g ∞ = ∞ := by
  have : PathConnectedSpace (OnePoint ℝ) := by
    let h := onePointEquivSphereOfFinrankEq (ι := Fin 2) (V := ℝ) (by simp)
    have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
    exact h.symm.surjective.pathConnectedSpace h.symm.continuous
  let γ := (PathConnectedSpace.joined ((0 : ℝ) : OnePoint ℝ) ∞).somePath
  exact ⟨{
    toFun := fun z => join (consHomeomorph p q) (z.2, γ z.1)
    continuous_toFun := (join _).continuous.comp
      (continuous_snd.prodMk (γ.continuous.comp continuous_fst))
    map_zero_left := fun a => congrArg (fun t => join (consHomeomorph p q) (a, t)) γ.source
    map_one_left := fun a => (congrArg (fun t => join (consHomeomorph p q) (a, t)) γ.target).trans
      (by induction a using OnePoint.rec <;> rfl)
    prop' := fun t => join_infty_left (consHomeomorph p q) (γ t) }⟩

end ComplementaryLemmas.SignSphere

namespace ComplementaryLemmas.C2SphereMap

/-- The exact sequence of `C₂₊ → S⁰ → S^σ`: a class of `π_★^{C₂}(S⁰)` is a multiple of `a_σ` exactly
if its underlying map is stably null-homotopic. -/
theorem exists_eq_mul_eulerClass_iff (x : C2Stem) :
    (∃ γ : C2Stem, x = γ * eulerClass.toStem) ↔ ∃ f : C2SphereMap, f.toStem = x ∧
      f.map.HomotopicWith (.const _ ∞) fun g => g ∞ = ∞ := by
  constructor
  · rintro ⟨γ, rfl⟩
    induction γ using Con.induction_on with
    | H γ =>
    obtain ⟨_, f, rfl⟩ := γ
    obtain ⟨g, _, hg, _, H⟩ := exists_suspend (.refl _ f.isEquivariant) 0 1 rfl rfl rfl rfl
    have hg' := isEquivariant_left H
    refine ⟨⟨_, _, _, _, g.comp (eulerInclusion _ _), hg'.comp (isEquivariant_eulerInclusion _ _)⟩,
      ?_, ?_⟩
    · refine congrArg ((↑) : C2StableMap → C2Stem) (Subtype.ext ?_)
      exact (stabilize_comp hg'.1).trans (congrArg₂ _ hg (stabilize_eulerInclusion _ _))
    · obtain ⟨F⟩ := homotopicWith_eulerInclusion (f.p + 0) f.q
      exact ⟨{
        toFun := fun z => g (F z)
        continuous_toFun := g.continuous.comp F.continuous
        map_zero_left := fun a => congrArg g (F.apply_zero a)
        map_one_left := fun a => (congrArg g (F.apply_one a)).trans hg'.1
        prop' := fun t => (congrArg g (F.prop t)).trans hg'.1 }⟩
  · rintro ⟨f, rfl, h⟩
    obtain ⟨g, hg, hgf⟩ := exists_comp_eulerInclusion f.isEquivariant h
    refine ⟨toStem ⟨_, _, _, _, g, hg⟩, congrArg ((↑) : C2StableMap → C2Stem) (Subtype.ext ?_)⟩
    change stabilize f.map = stabilize g * stabilize eulerClass.map
    rw [← hgf, ← stabilize_eulerInclusion f.p f.q]
    exact stabilize_comp hg.1

end ComplementaryLemmas.C2SphereMap

namespace ComplementaryLemmas.SignSphere

variable {p q m n p' q' m' n' : ℕ}

/-- A map whose stable map is that of a null-homotopic one is null-homotopic after suspension. -/
theorem exists_suspend_null {f : C(SignSphere p q, SignSphere m n)}
    (h : f.HomotopicWith (.const _ ∞) fun g => g ∞ = ∞) (r s : ℕ) (hp : p + r = p')
    (hq : q + s = q') (hm : m + r = m') (hn : n + s = n') :
    ∃ g : C(SignSphere p' q', SignSphere m' n'),
      extend g = extend f ∧ g ∞ = ∞ ∧ g.Nullhomotopic := by
  subst hp hq hm hn
  obtain ⟨F⟩ := h
  let F' : C(I × SignSphere (p + r) (q + s), SignSphere (m + r) (n + s)) :=
    ⟨_, continuous_suspend r s (f := fun t z => F (t, z)) F.continuous fun t => F.prop t⟩
  refine ⟨F'.curry 0, (extend_suspend r s _).trans (congrArg extend (funext F.apply_zero)), rfl, ∞,
    ⟨{ toContinuousMap := F'
       map_zero_left := fun _ => rfl
       map_one_left := fun z => ?_ }⟩⟩
  change suspend r s (fun z => F (1, z)) z = ∞
  simp only [F.apply_one, ContinuousMap.const_apply]
  induction z using OnePoint.rec <;> rfl

/-- The extension of an identity map is the identity. -/
theorem extend_id : extend (id : SignSphere p q → SignSphere p q) = 1 := by
  funext z
  induction z using OnePoint.rec with
  | infty => rfl
  | coe v =>
    have h (p : ℕ) (x : ℕ → ℝ) : splice p (x ∘ Fin.val : Fin p → ℝ) x = x := funext fun i => by
      simp only [splice]
      split_ifs with h
      exacts [rfl, congrArg x (by omega)]
    exact congrArg OnePoint.some (Prod.ext (h p v.1) (h q v.2))

/-- A map whose stable map is the identity is not null-homotopic. -/
theorem not_nullhomotopic_of_stabilize_eq_one {f : C(SignSphere p q, SignSphere m n)}
    (hf : f ∞ = ∞) (h : stabilize f = 1) : ¬ f.Nullhomotopic := by
  have e := congrArg (fun u => Multiplicative.toAdd u.1) h
  have e₁ : (p : ℤ) - m = 0 := congrArg Prod.fst e
  have e₂ : (q : ℤ) - n = 0 := congrArg Prod.snd e
  obtain rfl : p = m := by omega
  obtain rfl : q = n := by omega
  obtain rfl : f = .id _ := DFunLike.coe_injective
    (extend_injective hf rfl ((congrArg Prod.snd h).trans extend_id.symm))
  exact Brouwer.not_nullhomotopic_id_onePoint _

end ComplementaryLemmas.SignSphere

namespace ComplementaryLemmas.C2SphereMap

/-- No map that represents the unit of `π_★^{C₂}(S⁰)` is null-homotopic. -/
theorem not_null_of_toStem_eq_one {f : C2SphereMap} (hf : f.toStem = 1) :
    ¬ f.map.HomotopicWith (.const _ ∞) fun g => g ∞ = ∞ := by
  intro h
  obtain ⟨p, q, m, n, F, G, H, hF, hG⟩ := C2StableMap.homotopic.eq.1 hf
  replace hF : stabilize F = stabilize f.map := hF
  have e := congrArg (fun u => Multiplicative.toAdd u.1) hF
  have e₁ : (p : ℤ) - m = f.p - f.m := congrArg (fun v : ℤ × ℤ => v.1) e
  have e₂ : (q : ℤ) - n = f.q - f.n := congrArg (fun v : ℤ × ℤ => v.2) e
  obtain ⟨F', G', hF', hG', H'⟩ := exists_suspend H f.p f.q (Nat.add_comm _ _) (Nat.add_comm _ _)
    (show m + f.p = f.m + p by omega) (show n + f.q = f.n + q by omega)
  obtain ⟨g, hg, hg₀, hg'⟩ := exists_suspend_null h p q rfl rfl rfl rfl
  obtain rfl : F' = g := DFunLike.coe_injective (extend_injective (isEquivariant_left H').1 hg₀
    ((Prod.ext_iff.1 (hF'.trans hF)).2.trans hg.symm))
  have hG₀ := (isEquivariant_left H'.symm).1
  obtain ⟨K⟩ := H'
  obtain ⟨y, hy⟩ := hg'
  exact not_nullhomotopic_of_stabilize_eq_one hG₀ (hG'.trans hG) ⟨y, .trans ⟨K.toHomotopy.symm⟩ hy⟩

/-- The unit of `π_★^{C₂}(S⁰)` is not a multiple of `a_σ`, so that it is one of its own Mahowald
invariants with respect to `a_σ`. -/
theorem one_mem_mahowaldInvariant :
    (1 : C2Stem) ∈ Monoid.mahowaldInvariant eulerClass.toStem (1 : C2Stem) := by
  refine ⟨0, by simp, fun γ h => ?_⟩
  rw [zero_add, pow_one] at h
  obtain ⟨f, hf, hf'⟩ := (exists_eq_mul_eulerClass_iff 1).1 ⟨γ, h⟩
  exact not_null_of_toStem_eq_one hf hf'

/-- The underlying map of a Mahowald invariant with respect to `a_σ` is stably essential. -/
theorem not_null_of_mem_mahowaldInvariant {f : C2SphereMap} {α : C2Stem}
    (h : f.toStem ∈ Monoid.mahowaldInvariant eulerClass.toStem α) :
    ¬ f.map.HomotopicWith (.const _ ∞) fun g => g ∞ = ∞ := by
  intro h'
  obtain ⟨k, hk, hk'⟩ := h
  obtain ⟨γ, hγ⟩ := (exists_eq_mul_eulerClass_iff f.toStem).2 ⟨f, rfl, h'⟩
  exact hk' γ (by rw [hk, hγ, mul_assoc, ← pow_succ'])

/-- The degree of a homogeneous element of `π_★^{C₂}(S⁰)`, in `RO(C₂) = ℤ ⊕ ℤσ` written
multiplicatively. -/
def degree : C2Stem →* Multiplicative (ℤ × ℤ) :=
  C2StableMap.homotopic.lift ((MonoidHom.fst _ _).comp C2StableMap.subtype)
    fun _ _ ⟨_, _, _, _, _, _, _, hf, hg⟩ => (Con.ker_rel _).2
      ((Prod.ext_iff.1 hf).1.symm.trans (Prod.ext_iff.1 hg).1)

/-- A map `S^{p+qσ} → S^{m+nσ}` has degree `(p - m) + (q - n)σ`. -/
theorem degree_toStem (f : C2SphereMap) :
    degree f.toStem = .ofAdd ((f.p : ℤ) - f.m, (f.q : ℤ) - f.n) :=
  rfl

/-- A Mahowald invariant with respect to `a_σ` of a class of degree `a + bσ` has degree
`a + (b + k)σ` for some natural number `k`. -/
theorem exists_degree_eq {α γ : C2Stem}
    (h : γ ∈ Monoid.mahowaldInvariant eulerClass.toStem α) :
    ∃ k : ℕ, (degree γ).toAdd = (degree α).toAdd + (0, (k : ℤ)) := by
  obtain ⟨k, hk, -⟩ := h
  refine ⟨k, ?_⟩
  have e : (degree eulerClass.toStem).toAdd = ((0, -1) : ℤ × ℤ) := by
    simp [degree_toStem, eulerClass]
  rw [hk, map_mul, map_pow, toAdd_mul, toAdd_pow, e, add_assoc, left_eq_add]
  exact Prod.ext (by simp) (by simp)

end ComplementaryLemmas.C2SphereMap
