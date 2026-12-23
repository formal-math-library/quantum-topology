/-
A connected surface off which a class vanishes is dual to it and splits it.
-/
import Canon.Bridge.Proofs.Manifold3.CutHNN
import Canon.Bridge.Proofs.TwistedAlexander.NormSurface
import Canon.Lemmas.CircleFibration.WindingClass
import Canon.Lemmas.Topology.CircleCollapse
import Canon.Lemmas.TwistedAlexander.Detection.Splitting
import Canon.Manifold3.ThurstonNormOfHom

/-!
# Dual surface and splitting

Let a surjective class vanish on the loops off a connected collared π₁-injective surface with
connected complement.  The crossing of the collar has value `±1`, so, up to exchanging the two
push-offs, the group is split by the surface with height the class.  The collapse of the collar
onto the circle then induces the class, so the surface is dual to it.

## Main results

* `Manifold3.exists_collapse_fibre`: the collapse of a collar has the surface as a product fibre.
* `Canon.TwoSidedCut.windingNumber_crossing`: a map that winds along the collar.
* `Canon.TwoSidedCut.isSplitting_crossing`: the splitting.
* `Canon.TwoSidedCut.exists_isSplitting_and_isDualSurface`: both.
-/

noncomputable section

open Set Function Topology Real
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

namespace Manifold3

/-- The profile that clips the line to `[-1, 1]`. -/
private def clip (t : ℝ) : ℝ := max (-1) (min t 1)

private theorem isSaturatingProfile_clip : Topology.IsSaturatingProfile clip where
  continuous := continuous_const.max (continuous_id.min continuous_const)
  eq_one t ht := by simp [clip, ht]
  eq_neg_one t ht := by
    simp only [clip]
    rw [min_eq_left (by linarith), max_eq_left ht]

/-- **The collapse of a collar.**  A collar of a compact set gives a map to the circle that is one
exactly on the set, winds once along each fibre from height `-1` to height `1`, and makes the set
dual to the class it induces. -/
theorem exists_collapse_fibre {N : Type*} [TopologicalSpace N] [T2Space N] {C : Set N}
    (hC : IsCompact C) {e : C × ℝ → N} (he : IsOpenEmbedding e) (he0 : ∀ c, e (c, 0) = c) :
    ∃ f : C(N, Circle), (∀ c t, t ∈ Icc (-1 : ℝ) 1 → f (e (c, t)) = Circle.exp (π * t)) ∧
      (∀ y ∉ C, f y ≠ 1) ∧
      ∀ (x₀ : N) (φ : FundamentalGroup N x₀ →* Multiplicative ℤ),
        (∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ) →
          IsDualSurface φ C := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have hσ := isSaturatingProfile_clip
  let f : C(N, Circle) := ⟨collapseCircle clip e, continuous_collapseCircle hσ he⟩
  have hclip : ∀ t ∈ Icc (-1 : ℝ) 1, clip t = t := fun t ht => by
    simp [clip, ht.1, ht.2]
  have hfe : ∀ c t, t ∈ Icc (-1 : ℝ) 1 → f (e (c, t)) = Circle.exp (π * t) := fun c t ht => by
    show collapseCircle clip e (e (c, t)) = _
    rw [collapseCircle_apply he.injective, hclip t ht]
  have hpi : Circle.exp π ≠ 1 := fun h => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
    have hm1 : (2 * m : ℤ) = 1 := by
      have : ((2 * m : ℤ) : ℝ) * π = 1 * π := by push_cast; linarith
      exact_mod_cast mul_right_cancel₀ pi_ne_zero this
    omega
  -- values other than `-1` are taken in the open band only
  have hband : ∀ y, f y ≠ Circle.exp π → ∃ c, ∃ t ∈ Ioo (-1 : ℝ) 1, e (c, t) = y := by
    intro y hy
    by_contra! h
    refine hy ?_
    by_cases hy' : y ∈ e '' (univ ×ˢ Icc (-1) 1)
    · obtain ⟨⟨c, t⟩, ⟨-, ht⟩, rfl⟩ := hy'
      change t ∈ Icc (-1 : ℝ) 1 at ht
      rw [hfe c t ht]
      rcases lt_or_eq_of_le ht.1 with h1 | h1
      · rcases lt_or_eq_of_le ht.2 with h2 | h2
        · exact absurd rfl (h c t ⟨h1, h2⟩)
        · rw [h2, mul_one]
      · exact Circle.exp_eq_exp.2 ⟨-1, by rw [← h1]; push_cast; ring⟩
    · exact collapseCircle_of_notMem_band hσ he.injective hy'
  have hzero : ∀ y ∉ C, f y ≠ 1 := by
    intro y hy h1
    obtain ⟨c, t, ht, rfl⟩ := hband y (h1 ▸ hpi.symm)
    rw [hfe c t (Ioo_subset_Icc_self ht)] at h1
    have ht0 : t = 0 := by
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h1
      have h2 : π * t = π * (2 * m) := by linarith
      have h3 := mul_left_cancel₀ pi_ne_zero h2
      have hlo : (-1 : ℤ) < 2 * m := Int.cast_lt (R := ℝ).1 (by push_cast; linarith [ht.1])
      have hhi : 2 * m < (1 : ℤ) := Int.cast_lt (R := ℝ).1 (by push_cast; linarith [ht.2])
      rw [h3, show m = 0 by omega]
      simp
    exact hy (by rw [ht0, he0]; exact c.2)
  refine ⟨f, hfe, hzero, fun x₀ φ hφ => ?_⟩
  let U : Set Circle := {Circle.exp π}ᶜ
  -- the argument on `U`
  have harg : ∀ z : U, Complex.arg ((z : Circle) : ℂ) / π ∈ Ioo (-1 : ℝ) 1 := fun z => by
    constructor
    · rw [lt_div_iff₀ pi_pos, neg_one_mul]
      exact Complex.neg_pi_lt_arg _
    · rw [div_lt_one pi_pos]
      refine lt_of_le_of_ne (Complex.arg_le_pi _) fun h => z.2 ?_
      rw [mem_singleton_iff, ← Circle.exp_arg (z : Circle), h]
  have hargc : Continuous fun z : U => Complex.arg ((z : Circle) : ℂ) / π := by
    refine (continuous_iff_continuousAt.2 fun z => ?_).div_const π
    have h1 : Continuous fun w : ↥U => ((w : Circle) : ℂ) := by fun_prop
    refine ContinuousAt.comp (g := Complex.arg) (f := fun w : ↥U => ((w : Circle) : ℂ)) (x := z)
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.2
        ⟨fun h => z.2 ?_, Circle.coe_ne_zero _⟩)) h1.continuousAt
    rw [mem_singleton_iff, ← Circle.exp_arg (z : Circle), h]
  have hfU : ∀ z : U, ∀ c, f (e (c, Complex.arg ((z : Circle) : ℂ) / π)) = z := fun z c => by
    rw [hfe c _ (Ioo_subset_Icc_self (harg z)), mul_div_cancel₀ _ pi_ne_zero, Circle.exp_arg]
  have hr : ∀ x : ↥(f ⁻¹' U), (x : N) ∈ range e := fun x => by
    obtain ⟨c, t, -, h⟩ := hband x x.2
    exact ⟨(c, t), h⟩
  let q : ↥(f ⁻¹' U) → C × ℝ := fun x => he.isEmbedding.toHomeomorph.symm ⟨x, hr x⟩
  have hq : ∀ x, e (q x) = x := fun x =>
    congrArg Subtype.val (he.isEmbedding.toHomeomorph.apply_symm_apply ⟨x, hr x⟩)
  have hqc : Continuous q := he.isEmbedding.toHomeomorph.symm.continuous.comp
    (continuous_subtype_val.subtype_mk _)
  let h : ↥(f ⁻¹' U) ≃ₜ ↥U × ↥C :=
    { toFun := fun x => (⟨f x, x.2⟩, (q x).1)
      invFun := fun z => ⟨e (z.2, Complex.arg ((z.1 : Circle) : ℂ) / π), by
        show f _ ∈ U
        rw [hfU]
        exact z.1.2⟩
      left_inv := fun x => by
        obtain ⟨c, t, ht, hx⟩ := hband x x.2
        have hqx : q x = (c, t) := he.injective ((hq x).trans hx.symm)
        refine Subtype.ext (Eq.trans ?_ hx)
        show e ((q x).1, Complex.arg ((f x : Circle) : ℂ) / π) = _
        rw [hqx, ← hx, hfe c t (Ioo_subset_Icc_self ht), Circle.arg_exp
          (by nlinarith [pi_pos, ht.1]) (by nlinarith [pi_pos, ht.2]),
          mul_div_cancel_left₀ _ pi_ne_zero]
      right_inv := fun z => by
        refine Prod.ext (Subtype.ext (hfU z.1 z.2)) ?_
        exact congrArg Prod.fst (show q _ = (z.2, _) from he.injective (hq _))
      continuous_toFun :=
        ((f.continuous.comp continuous_subtype_val).subtype_mk _).prodMk (continuous_fst.comp hqc)
      continuous_invFun := Continuous.subtype_mk (he.continuous.comp
        (continuous_snd.prodMk (hargc.comp continuous_fst))) fun z => by
          show f _ ∈ U
          simp only [Function.comp_apply]
          rw [hfU]
          exact z.1.2 }
  refine ⟨f, 1, U, h, isClosed_singleton.isOpen_compl, hpi.symm, ?_, fun x => rfl, hφ⟩
  ext y
  refine ⟨fun hy => not_not.1 fun hyC => hzero y hyC hy, fun hy => ?_⟩
  show f y = 1
  rw [show y = e (⟨y, hy⟩, 0) from (he0 ⟨y, hy⟩).symm, hfe _ _ (by norm_num), mul_zero,
    Circle.exp_zero]

end Manifold3

namespace Path

/-- A lift of two paths gives a lift of their concatenation. -/
private theorem exp_trans {X : Type*} [TopologicalSpace X] {x y z : X} {a b c : ℝ}
    (f : C(X, Circle)) {p : Path x y} {q : Path y z} {P : Path a b} {Q : Path b c}
    (hP : ∀ t, Circle.exp (P t) = f (p t)) (hQ : ∀ t, Circle.exp (Q t) = f (q t)) (t : I) :
    Circle.exp (P.trans Q t) = f (p.trans q t) := by
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact hP _
  · exact hQ _

end Path

namespace Canon.TwoSidedCut

open TwistedAlexanderB.Detection

variable {M : Type} [TopologicalSpace M] (E : TwoSidedCut M) {u₀ : M} (hu₀ : u₀ ∈ E.surfaceᶜ)
  {s : E.surface} {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
  (σa : Path (⟨u₀, hu₀⟩ : ↥E.surfaceᶜ) (E.sideMap ha s))
  (σb : Path (⟨u₀, hu₀⟩ : ↥E.surfaceᶜ) (E.sideMap hb s))

/-- The push-off of a π₁-injective set is injective. -/
theorem injective_sideHom (hinj : IsPi1Injective E.surface) :
    Injective (E.sideHom hu₀ ha σa) := by
  show Injective ((FundamentalGroup.fundamentalGroupMulEquivOfPath σa).symm ∘
    FundamentalGroup.map (E.sideMap ha) s)
  refine (FundamentalGroup.fundamentalGroupMulEquivOfPath σa).symm.injective.comp ?_
  let ι : C(E.surface, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let v : C(↥E.surfaceᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let F : ι.Homotopy (v.comp (E.sideMap ha)) :=
    { toFun := fun p => E.collar (p.2, a * (p.1 : ℝ))
      continuous_toFun := E.isOpenEmbedding.continuous.comp (by fun_prop)
      map_zero_left := fun c => by simp [E.collar_zero, ι]
      map_one_left := fun c => by simp [v, sideMap] }
  intro c c' h
  refine hinj s ((FundamentalGroup.fundamentalGroupMulEquivOfPath (F.evalAt s)).injective ?_)
  rw [← FundamentalGroup.map_eq_mulEquivOfPath_of_homotopy F,
    ← FundamentalGroup.map_eq_mulEquivOfPath_of_homotopy F, FundamentalGroup.map_comp_apply,
    FundamentalGroup.map_comp_apply, h]

/-- **Winding along the collar.**  A map to the circle that winds `k = ±1` times from height `-1`
to height `1` and misses one off the set has winding number `k` on the crossing. -/
theorem windingNumber_crossing (hb' : b = -1) (ha' : a = 1) (f : C(M, Circle)) {k : ℤ}
    (hk : k = 1 ∨ k = -1)
    (hf : ∀ t ∈ Icc (-1 : ℝ) 1, f (E.collar (s, t)) = Circle.exp (π * (k * t)))
    (hf1 : ∀ y ∉ E.surface, f y ≠ 1) :
    Circle.windingNumber (f u₀)
      (FundamentalGroup.map f u₀ (E.crossing hu₀ ha hb σa σb)) = Multiplicative.ofAdd k := by
  subst ha' hb'
  let v : C(↥E.surfaceᶜ, M) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨F, hF⟩ := Circle.exists_log_of_ne_one (f.comp v) fun y => hf1 y y.2
  have hexp : ∀ t, t = (1 : ℝ) ∨ t = -1 → Circle.exp (π * (k * t)) = Circle.exp π := fun t ht => by
    have h2 : Circle.exp (-π) = Circle.exp π :=
      Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
    rcases hk with rfl | rfl <;> rcases ht with rfl | rfl <;> norm_num [h2]
  have hval : ∀ y : ↥E.surfaceᶜ, f y = Circle.exp π → F y = -π := fun y hy => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hF y).1.trans hy)
    obtain ⟨h1, h2⟩ := (hF y).2
    have hlo : ((-2 : ℤ) : ℝ) < ((m : ℤ) : ℝ) := by push_cast; nlinarith [pi_pos]
    have hhi : ((m : ℤ) : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; nlinarith [pi_pos]
    have := Int.cast_lt.1 hlo
    have := Int.cast_lt.1 hhi
    rw [hm, show m = -1 by omega]
    push_cast
    ring
  have hya : F (E.sideMap ha s) = -π := hval _ (by
    show f (E.collar (s, 1)) = _
    rw [hf 1 (by norm_num), hexp 1 (Or.inl rfl)])
  have hyb : F (E.sideMap hb s) = -π := hval _ (by
    show f (E.collar (s, -1)) = _
    rw [hf (-1) (by norm_num), hexp (-1) (Or.inr rfl)])
  let P₁ : Path (F ⟨u₀, hu₀⟩) (-π) := (σb.map F.continuous).cast rfl hyb.symm
  let P₂ : Path (-π) (-π + k * (2 * π)) := Path.segment _ _
  let P₃ : Path (-π + k * (2 * π)) (F ⟨u₀, hu₀⟩ + k * (2 * π)) :=
    ((σa.map (f := fun y => F y + k * (2 * π)) (by fun_prop)).symm).cast
      (by rw [hya]) rfl
  let loop : Path u₀ u₀ :=
    (E.sidePath hu₀ hb σb).trans ((E.fibrePath s (-1) 1).trans (E.sidePath hu₀ ha σa).symm)
  have hper : ∀ y, Circle.exp (F y + k * (2 * π)) = f (v y) := fun y => by
    rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, (hF y).1]
    rfl
  have hlift : ∀ t, Circle.exp ((P₁.trans (P₂.trans P₃)) t) = f (loop t) := by
    refine Path.exp_trans f (fun t => (hF _).1) (Path.exp_trans f (fun t => ?_) fun t => ?_)
    · have ht : AffineMap.lineMap (-1 : ℝ) 1 (t : ℝ) ∈ Icc (-1 : ℝ) 1 := by
        rw [AffineMap.lineMap_apply_ring]
        constructor <;> linarith [t.2.1, t.2.2]
      rw [E.fibrePath_apply, hf _ ht]
      show Circle.exp (AffineMap.lineMap (-π) (-π + k * (2 * π)) (t : ℝ)) = _
      rw [AffineMap.lineMap_apply_ring, AffineMap.lineMap_apply_ring]
      rcases hk with rfl | rfl
      · congr 1
        push_cast
        ring
      · exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
    · exact hper _
  have hloop : E.crossing hu₀ ha hb σa σb = FundamentalGroup.fromPath (qmk loop) := by
    simp only [crossing, loop, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  refine (Circle.ofAdd_round_monodromy_exp _ _).trans ?_
  rw [hloop]
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (loop.map f.continuous)
    ⟨_, (P₁.trans (P₂.trans P₃)).continuous⟩ hlift k).2 ?_
  simp

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ U ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ U → l.Homotopic (Path.refl a))
  (hS : PathConnectedSpace E.surface) (hM : IsTopologicalManifoldWithBoundary 3 M)
  (hb' : b = -1) (ha' : a = 1)

include hloc hS hM hb' ha'

/-- The crossing and the loops off the surface generate, so a surjective class that vanishes on
the latter is `±1` on the former. -/
theorem map_crossing_eq_or (hinj : IsPi1Injective E.surface)
    {φ : FundamentalGroup M u₀ →* Multiplicative ℤ} (hφ : Surjective φ)
    (hker : ∀ l, φ (E.complHom hu₀ l) = 1) :
    φ (E.crossing hu₀ ha hb σa σb) = Multiplicative.ofAdd 1 ∨
      φ (E.crossing hu₀ ha hb σa σb) = Multiplicative.ofAdd (-1) := by
  obtain ⟨θ, hconj, -, hbij⟩ :=
    E.exists_hnn_bijective_of_isPi1Injective hu₀ ha hb σa σb hb' ha' hloc hS hM hinj
  set t := E.crossing hu₀ ha hb σa σb
  have hdvd : ∀ y, (φ t).toAdd ∣ (φ y).toAdd := by
    intro y
    obtain ⟨w, rfl⟩ := hbij.2 y
    induction w using HNNExtension.induction_on with
    | of g => simp [hker]
    | t => simp [t]
    | mul x y hx hy => rw [map_mul, map_mul, toAdd_mul]; exact dvd_add hx hy
    | inv x hx => rw [map_inv, map_inv, toAdd_inv]; exact hx.neg_right
  obtain ⟨y, hy⟩ := hφ (Multiplicative.ofAdd 1)
  have := hdvd y
  rw [hy, toAdd_ofAdd] at this
  rcases Int.isUnit_iff.1 (isUnit_of_dvd_one this) with h | h
  · exact Or.inl (Multiplicative.toAdd.injective h)
  · exact Or.inr (Multiplicative.toAdd.injective h)

/-- **The splitting.**  A class that vanishes off the surface and is one on the crossing is split
by the two push-offs. -/
theorem isSplitting_crossing (hinj : IsPi1Injective E.surface)
    {φ : FundamentalGroup M u₀ →* Multiplicative ℤ} (hker : ∀ l, φ (E.complHom hu₀ l) = 1)
    (ht : φ (E.crossing hu₀ ha hb σa σb) = Multiplicative.ofAdd 1) :
    IsSplitting φ (E.sideHom hu₀ hb σb) (E.sideHom hu₀ ha σa) (E.complHom hu₀)
      (E.crossing hu₀ ha hb σa σb) where
  map_t := ht
  map_base := hker
  conj c := mul_inv_eq_iff_eq_mul.2 (E.crossing_mul_sideHom hu₀ ha hb σa σb c)
  lift {H} _ β x hx := by
    obtain ⟨θ, hconj, hθ, hbij⟩ :=
      E.exists_hnn_bijective_of_isPi1Injective hu₀ ha hb σa σb hb' ha' hloc hS hM hinj
    let L := MulEquiv.ofBijective _ hbij
    have hL : ∀ w, L w = HNNExtension.lift (E.complHom hu₀) (E.crossing hu₀ ha hb σa σb) hconj w :=
      fun _ => rfl
    let Φ : HNNExtension _ _ _ θ →* H := HNNExtension.lift β x fun c => by
      obtain ⟨_, d, rfl⟩ := c
      rw [hθ, ← hx d, inv_mul_cancel_right]
    refine ⟨Φ.comp L.symm.toMonoidHom, ⟨?_, ?_⟩, fun Ψ hΨ => ?_⟩
    · ext g
      show Φ (L.symm (E.complHom hu₀ g)) = β g
      rw [show L.symm (E.complHom hu₀ g) = HNNExtension.of g from
        L.symm_apply_eq.2 (by rw [hL, HNNExtension.lift_of]), HNNExtension.lift_of]
    · show Φ (L.symm (E.crossing hu₀ ha hb σa σb)) = x
      rw [show L.symm (E.crossing hu₀ ha hb σa σb) = HNNExtension.t from
        L.symm_apply_eq.2 (by rw [hL, HNNExtension.lift_t]), HNNExtension.lift_t]
    · have h : Ψ.comp L.toMonoidHom = Φ := by
        refine HNNExtension.hom_ext (MonoidHom.ext fun g => ?_) ?_
        · show Ψ (L (HNNExtension.of g)) = Φ (HNNExtension.of g)
          rw [hL, HNNExtension.lift_of, HNNExtension.lift_of, ← hΨ.1]
          rfl
        · show Ψ (L HNNExtension.t) = Φ HNNExtension.t
          rw [hL, HNNExtension.lift_t, HNNExtension.lift_t, hΨ.2]
      ext y
      rw [← h]
      simp

include ha hb σa σb in
/-- **Dual surface and splitting.**  A surjective class that vanishes off a connected π₁-injective
surface is split by it, and the surface is dual to it. -/
theorem exists_isSplitting_and_isDualSurface
    (hinj : IsPi1Injective E.surface) {φ : FundamentalGroup M u₀ →* Multiplicative ℤ}
    (hφ : Surjective φ) (hker : ∀ l, φ (E.complHom hu₀ l) = 1) :
    (∃ (p m : FundamentalGroup E.surface s →* FundamentalGroup ↥E.surfaceᶜ ⟨u₀, hu₀⟩)
      (t : FundamentalGroup M u₀), Injective p ∧ Injective m ∧
        IsSplitting φ p m (E.complHom hu₀) t) ∧
    ∃ f : C(M, Circle), (∀ γ, Circle.windingNumber (f u₀) (FundamentalGroup.map f u₀ γ) = φ γ) ∧
      ∀ (x₀ : M) (ψ : FundamentalGroup M x₀ →* Multiplicative ℤ),
        (∀ γ, Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = ψ γ) →
          Manifold3.IsDualSurface ψ E.surface := by
  have hiA := E.injective_sideHom hu₀ ha σa hinj
  have hiB := E.injective_sideHom hu₀ hb σb hinj
  set t := E.crossing hu₀ ha hb σa σb with htdef
  have hor := E.map_crossing_eq_or hu₀ ha hb σa σb hloc hS hM hb' ha' hinj hφ hker
  -- the splitting, and a map with the values of the class
  obtain ⟨k, hk, htk⟩ : ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ φ t = Multiplicative.ofAdd k :=
    hor.elim (fun h => ⟨1, Or.inl rfl, h⟩) fun h => ⟨-1, Or.inr rfl, h⟩
  obtain ⟨f, hf, hf1, hdual⟩ := Manifold3.exists_collapse_fibre E.isCompact
    (e := fun z : E.surface × ℝ => E.collar (z.1, (k : ℝ) * z.2))
    (E.isOpenEmbedding.comp ((IsOpenEmbedding.id.prodMap
      (Homeomorph.mulLeft₀ (k : ℝ) (by rcases hk with rfl | rfl <;> norm_num)).isOpenEmbedding)))
    fun c => by simp [E.collar_zero]
  have hkk : (k : ℝ) * k = 1 := by rcases hk with rfl | rfl <;> norm_num
  have hfc : ∀ u ∈ Icc (-1 : ℝ) 1, f (E.collar (s, u)) = Circle.exp (π * (k * u)) := fun u hu => by
    rw [← hf s (k * u) (by rcases hk with rfl | rfl <;> push_cast <;>
      constructor <;> linarith [hu.1, hu.2])]
    simp [← mul_assoc, hkk]
  have hwt : Circle.windingNumber (f u₀) (FundamentalGroup.map f u₀ t) = φ t :=
    (E.windingNumber_crossing hu₀ ha hb σa σb hb' ha' f hk hfc hf1).trans htk.symm
  have hwl : ∀ l, Circle.windingNumber (f u₀) (FundamentalGroup.map f u₀ (E.complHom hu₀ l)) =
      φ (E.complHom hu₀ l) := fun l => by
    obtain ⟨F, hF⟩ := Circle.exists_log_of_ne_one
      (f.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(↥E.surfaceᶜ, M))) fun y => hf1 y y.2
    rw [hker]
    refine (congrArg _ (FundamentalGroup.map_comp_apply f
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥E.surfaceᶜ, M)) ⟨u₀, hu₀⟩ l).symm).trans ?_
    exact (congrArg _ (Circle.map_eq_one_of_lift _ F (fun y => (hF y).1) ⟨u₀, hu₀⟩ l)).trans
      (map_one _)
  obtain ⟨p, m, t', hp, hm, hspl, ht'⟩ : ∃ (p m : FundamentalGroup E.surface s →*
      FundamentalGroup ↥E.surfaceᶜ ⟨u₀, hu₀⟩) (t' : FundamentalGroup M u₀),
      Injective p ∧ Injective m ∧ IsSplitting φ p m (E.complHom hu₀) t' ∧ (t' = t ∨ t' = t⁻¹) := by
    rcases hk with rfl | rfl
    · exact ⟨_, _, t, hiB, hiA,
        E.isSplitting_crossing hu₀ ha hb σa σb hloc hS hM hb' ha' hinj hker htk, Or.inl rfl⟩
    · have h := (E.isSplitting_crossing hu₀ ha hb σa σb hloc hS hM hb' ha' hinj (φ := φ⁻¹)
        (fun l => by rw [MonoidHom.inv_apply, hker, inv_one])
        (by rw [MonoidHom.inv_apply, htk]; rfl)).inv
      rw [inv_inv] at h
      exact ⟨_, _, _, hiA, hiB, h, Or.inr rfl⟩
  refine ⟨⟨p, m, t', hp, hm, hspl⟩, f, ?_, hdual⟩
  have heq : (Circle.windingNumber (f u₀)).comp (FundamentalGroup.map f u₀) = φ :=
    hspl.hom_ext (MonoidHom.ext fun l => hwl l) (by
      rcases ht' with rfl | rfl
      · exact hwt
      · rw [map_inv, map_inv]
        exact congrArg _ hwt)
  exact fun γ => DFunLike.congr_fun heq γ

end Canon.TwoSidedCut

end
