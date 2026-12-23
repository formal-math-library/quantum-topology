import Canon.Lemmas.CobordismProgram.StructuredFamily
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Structured families pulled back along changes of the times

A change of the times moves every time on its own, by an increasing map of the line that depends
smoothly on the parameter.  A family of manifolds with a tangential structure in `ℝ^∞ × ℝ^d` is
pulled back along it: a vector `(v, u)` is tangent to the pullback where `(v, φ' u)` is tangent to
the family, and its value in the bundle is the value of that vector.

## Main definitions

* `HigherBord.IsTimeChange φ φ'`: the changes of the times, with their derivatives.
* `HigherBord.timeGraph φ φ'`: the map of graph spaces along which graphs are pulled back.

## Main results

* `HigherBord.IsTimeChange.exists_isFamily`: the pullback of a family with a bundle map.
-/

open Bundle CobordismProgram
open scoped ContDiff

namespace HigherBord

variable {r d l n : ℕ}

/-- A smooth family of changes of the times: for every parameter, each time moves by an increasing
map of the line with a positive derivative. -/
structure IsTimeChange (φ φ' : Fin d → ℝ → ExtSimplex l → ℝ) : Prop where
  /-- The map is smooth in the time and the parameter together. -/
  smooth : ∀ i, ∃ Φ : ℝ × (Fin (l + 1) → ℝ) → ℝ, ContDiff ℝ ∞ Φ ∧ ∀ t s, Φ (t, s.1) = φ i t s
  /-- The second function is the derivative in the time. -/
  hasDerivAt : ∀ i t s, HasDerivAt (fun u => φ i u s) (φ' i t s) t
  /-- The derivative is positive. -/
  pos : ∀ i t s, 0 < φ' i t s

/-- The map of `ℝ^d × |Δ^l|_e` given by a change of the times. -/
def timeBase (φ : Fin d → ℝ → ExtSimplex l → ℝ) (q : (Fin d → ℝ) × ExtSimplex l) :
    (Fin d → ℝ) × ExtSimplex l :=
  (fun i => φ i (q.1 i) q.2, q.2)

/-- The map of `ℝ^r × ℝ^d × |Δ^l|_e` given by a change of the times. -/
def timeTotal (φ : Fin d → ℝ → ExtSimplex l → ℝ) (x : Total r d l) : Total r d l :=
  (x.1, timeBase φ x.2)

/-- The map of graph spaces given by a change of the times: points and vectors move, values in the
bundle stay. -/
def timeGraph {X F : Type} {E : X → Type} (φ φ' : Fin d → ℝ → ExtSimplex l → ℝ)
    (z : GraphInf F E d l) : GraphInf F E d l :=
  (((z.1.1.1, timeBase φ z.1.1.2),
    (z.1.2.1, fun i => φ' i (z.1.1.2.1 i) z.1.1.2.2 * z.1.2.2 i)), z.2)

namespace IsTimeChange

variable {φ φ' : Fin d → ℝ → ExtSimplex l → ℝ} {M : Set (Total r d l)}
  {Ω : Set ((Fin d → ℝ) × ExtSimplex l)}

/-- A change of the times is continuous. -/
theorem continuous (h : IsTimeChange φ φ') (i : Fin d) :
    Continuous fun p : ℝ × ExtSimplex l => φ i p.1 p.2 := by
  obtain ⟨Φ, hΦ, hφ⟩ := h.smooth i
  exact (hΦ.continuous.comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).congr fun p => hφ p.1 p.2

/-- A change of the times is increasing. -/
theorem strictMono (h : IsTimeChange φ φ') (i : Fin d) (s : ExtSimplex l) :
    StrictMono fun t => φ i t s :=
  strictMono_of_deriv_pos fun t => by
    rw [(h.hasDerivAt i t s).deriv]
    exact h.pos i t s

/-- The derivative of an extension in the time is the derivative of the change. -/
theorem fderiv_eq (h : IsTimeChange φ φ') {i : Fin d} {Φ : ℝ × (Fin (l + 1) → ℝ) → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (hφ : ∀ t s, Φ (t, s.1) = φ i t s) (t : ℝ) (s : ExtSimplex l) :
    fderiv ℝ Φ (t, s.1) (1, 0) = φ' i t s := by
  have h1 : HasDerivAt (fun u : ℝ => Φ (u, s.1)) (fderiv ℝ Φ (t, s.1) (1, 0)) t :=
    (hΦ.differentiable (by simp) (t, s.1)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t s.1))
  simp only [hφ] at h1
  exact h1.unique (h.hasDerivAt i t s)

/-- The derivative of a change of the times is continuous. -/
theorem continuous_deriv (h : IsTimeChange φ φ') (i : Fin d) :
    Continuous fun p : ℝ × ExtSimplex l => φ' i p.1 p.2 := by
  obtain ⟨Φ, hΦ, hφ⟩ := h.smooth i
  refine (((hΦ.continuous_fderiv (by simp)).comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).clm_apply
      (continuous_const (y := ((1 : ℝ), (0 : Fin (l + 1) → ℝ))))).congr fun p => ?_
  exact h.fderiv_eq hΦ hφ p.1 p.2

/-- The induced map of `ℝ^d × |Δ^l|_e` is continuous. -/
theorem continuous_timeBase (h : IsTimeChange φ φ') : Continuous (timeBase φ) :=
  (continuous_pi fun i => (h.continuous i).comp
    (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)).prodMk continuous_snd

/-- The induced map of total spaces is continuous. -/
theorem continuous_timeTotal (h : IsTimeChange φ φ') :
    Continuous (timeTotal φ : Total r d l → Total r d l) :=
  continuous_fst.prodMk (h.continuous_timeBase.comp continuous_snd)

/-- A local equation of a family is pulled back along a change of the times. The pulled back
equation has the same vertical kernel up to the derivative of the change, and every direction of
the parameters is reached. -/
theorem exists_equation (h : IsTimeChange φ φ') {c : ℕ} {G : Ambient r d l → Fin c → ℝ}
    {x : Total r d l} (hG : IsLocalEquation (Total.toAmbient '' M) (timeTotal φ x).toAmbient G) :
    ∃ G' : Ambient r d l → Fin c → ℝ,
      IsLocalEquation (Total.toAmbient '' (timeTotal φ ⁻¹' M)) x.toAmbient G' ∧
      (∀ v u, fderiv ℝ G' x.toAmbient (v, u, 0) = fderiv ℝ G (timeTotal φ x).toAmbient
        (v, fun i => φ' i (x.2.1 i) x.2.2 * u i, 0)) ∧
      (∀ e, fderiv ℝ G' x.toAmbient e = 0 →
        ∃ e', fderiv ℝ G (timeTotal φ x).toAmbient e' = 0 ∧ e'.2.2 = e.2.2) ∧
      ∀ e', fderiv ℝ G (timeTotal φ x).toAmbient e' = 0 →
        ∃ e, fderiv ℝ G' x.toAmbient e = 0 ∧ e.2.2 = e'.2.2 := by
  choose Φ hΦ hφ using h.smooth
  let Ψ : Ambient r d l → Ambient r d l := fun e => (e.1, fun i => Φ i (e.2.1 i, e.2.2), e.2.2)
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_fst.prodMk ((contDiff_pi.2 fun i => (hΦ i).comp
    (((contDiff_apply ℝ ℝ i).comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd))
  have hΨx : ∀ y : Total r d l, Ψ y.toAmbient = (timeTotal φ y).toAmbient := fun y =>
    Prod.ext rfl (Prod.ext (funext fun i => hφ i _ _) rfl)
  let pr : Fin d → Ambient r d l →L[ℝ] ℝ × (Fin (l + 1) → ℝ) := fun i =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.fst ℝ _ _).comp
      (ContinuousLinearMap.snd ℝ _ _))).prod ((ContinuousLinearMap.snd ℝ _ _).comp
        (ContinuousLinearMap.snd ℝ _ _))
  have hd : ∀ e, fderiv ℝ Ψ x.toAmbient e =
      (e.1, fun i => fderiv ℝ (Φ i) (x.2.1 i, x.2.2.1) (e.2.1 i, e.2.2), e.2.2) := fun e => by
    have h1 : HasFDerivAt Ψ ((ContinuousLinearMap.fst ℝ _ _).prod
        ((ContinuousLinearMap.pi fun i => (fderiv ℝ (Φ i) (pr i x.toAmbient)).comp (pr i)).prod
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))) x.toAmbient :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_pi.2 fun i =>
        ((hΦ i).differentiable (by simp) (pr i x.toAmbient)).hasFDerivAt.comp x.toAmbient
          (pr i).hasFDerivAt).prodMk (hasFDerivAt_snd.comp _ hasFDerivAt_snd))
    rw [h1.fderiv]
    rfl
  have hsplit : ∀ i (a : ℝ) (w : Fin (l + 1) → ℝ), fderiv ℝ (Φ i) (x.2.1 i, x.2.2.1) (a, w) =
      φ' i (x.2.1 i) x.2.2 * a + fderiv ℝ (Φ i) (x.2.1 i, x.2.2.1) (0, w) := fun i a w => by
    have : ((a, w) : ℝ × (Fin (l + 1) → ℝ)) = a • ((1 : ℝ), (0 : Fin (l + 1) → ℝ)) + (0, w) := by
      simp
    rw [this, map_add, map_smul, h.fderiv_eq (hΦ i) (hφ i), smul_eq_mul, mul_comm]
  have hsurj : ∀ e, ∃ e', fderiv ℝ Ψ x.toAmbient e' = e ∧ e'.2.2 = e.2.2 := fun e => by
    refine ⟨(e.1, fun i => (e.2.1 i - fderiv ℝ (Φ i) (x.2.1 i, x.2.2.1) (0, e.2.2)) /
      φ' i (x.2.1 i) x.2.2, e.2.2), ?_, rfl⟩
    rw [hd]
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    show fderiv ℝ (Φ i) (x.2.1 i, x.2.2.1) (_, e.2.2) = e.2.1 i
    rw [hsplit, mul_div_cancel₀ _ (h.pos i _ _).ne']
    ring
  obtain ⟨hGs, hGsurj, U, hU, hxU, hMU⟩ := hG
  have hfd : ∀ e, fderiv ℝ (G ∘ Ψ) x.toAmbient e =
      fderiv ℝ G (timeTotal φ x).toAmbient (fderiv ℝ Ψ x.toAmbient e) := fun e => by
    rw [fderiv_comp _ (hGs.differentiable (by simp) _) (hΨ.differentiable (by simp) _), hΨx]
    rfl
  refine ⟨G ∘ Ψ, ⟨hGs.comp hΨ, fun y => ?_, Ψ ⁻¹' U, hU.preimage hΨ.continuous, ?_, ?_⟩,
    fun v u => ?_, fun e he => ?_, fun e' he' => ?_⟩
  · obtain ⟨e, rfl⟩ := hGsurj y
    obtain ⟨e', he', -⟩ := hsurj e
    exact ⟨e', by rw [hfd, he']⟩
  · show Ψ x.toAmbient ∈ U
    rwa [hΨx]
  · have hpre : Total.toAmbient '' (timeTotal φ ⁻¹' M) = Ψ ⁻¹' (Total.toAmbient '' M) := by
      ext e
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, hy, (hΨx y).symm⟩
      · rintro ⟨y, hy, hye⟩
        have he : Total.toAmbient ((e.1, e.2.1, y.2.2) : Total r d l) = e :=
          Prod.ext rfl (Prod.ext rfl (congrArg (fun z => z.2.2) hye))
        refine ⟨_, ?_, he⟩
        rw [← he, hΨx] at hye
        rw [Set.mem_preimage, ← Total.toAmbient_injective hye]
        exact hy
    rw [hpre, ← Set.preimage_inter, hMU]
    rfl
  · rw [hfd, hd]
    refine congrArg _ (Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl))
    show fderiv ℝ (Φ i) (x.2.1 i, x.2.2.1) (u i, 0) = _
    rw [hsplit, Prod.mk_zero_zero, map_zero, add_zero]
  · exact ⟨_, (hfd e).symm.trans he, by rw [hd]⟩
  · obtain ⟨e, he, h2⟩ := hsurj e'
    exact ⟨e, by rw [hfd, he, he'], h2⟩

/-- The pullback of a family along a change of the times is a family. -/
theorem isFamily (h : IsTimeChange φ φ') (hM : CobordismProgram.IsFamily n Ω M) :
    CobordismProgram.IsFamily n (timeBase φ ⁻¹' Ω) (timeTotal φ ⁻¹' M) where
  mem_domain x hx := hM.mem_domain _ hx
  isCompact_inter K hK hKc := by
    have hC := hM.isCompact_inter _ (Set.image_subset_iff.2 hK) (hKc.image h.continuous_timeBase)
    refine ((hC.image continuous_fst).prod hKc).of_isClosed_subset ?_ ?_
    · rw [show timeTotal φ ⁻¹' M ∩ Prod.snd ⁻¹' K =
        timeTotal φ ⁻¹' (M ∩ Prod.snd ⁻¹' (timeBase φ '' K)) ∩ Prod.snd ⁻¹' K from
          Set.ext fun x => ⟨fun hx => ⟨⟨hx.1, x.2, hx.2, rfl⟩, hx.2⟩, fun hx => ⟨hx.1.1, hx.2⟩⟩]
      exact (hC.isClosed.preimage h.continuous_timeTotal).inter
        (hKc.isClosed.preimage continuous_snd)
    · exact fun x hx => ⟨⟨timeTotal φ x, ⟨hx.1, x.2, hx.2, rfl⟩, rfl⟩, hx.2⟩
  submersion x hx := by
    obtain ⟨-, c, G, hc, hG, h1, h2⟩ := hM.submersion _ hx
    obtain ⟨G', hG', -, h3, h4⟩ := h.exists_equation hG
    refine ⟨⟨x, hx, rfl⟩, c, G', hc, hG', fun e he => ?_, fun w hw => ?_⟩
    · obtain ⟨e', he', hee⟩ := h3 e he
      have := h1 e' he'
      rwa [show simplexProj r d l e' = simplexProj r d l e from hee] at this
    · obtain ⟨e', he', rfl⟩ := h2 w hw
      obtain ⟨e, he, hee⟩ := h4 e' he'
      exact ⟨e, he, hee⟩

/-- The vertical vectors of the pullback of a family along a change of the times. -/
theorem mem_verticalSpace (h : IsTimeChange φ φ') (hM : CobordismProgram.IsFamily n Ω M)
    {x : Total r d l} (hx : timeTotal φ x ∈ M) (v : (Fin r → ℝ) × (Fin d → ℝ)) :
    v ∈ verticalSpace (timeTotal φ ⁻¹' M) x ↔
      (v.1, fun i => φ' i (x.2.1 i) x.2.2 * v.2 i) ∈ verticalSpace M (timeTotal φ x) := by
  obtain ⟨-, c, G, -, hG, -⟩ := hM.submersion _ hx
  obtain ⟨G', hG', hGG', -⟩ := h.exists_equation hG
  unfold verticalSpace
  rw [Submodule.mem_comap, Submodule.mem_comap, tangentSpace_eq_ker hG ⟨_, hx, rfl⟩,
    tangentSpace_eq_ker hG' ⟨x, hx, rfl⟩]
  exact Eq.congr (hGG' _ _) rfl

variable {X F : Type} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)]

/-- **The pullback of a family with a bundle map** along a change of the times, over any open set
that the change sends to the domain of the family. -/
theorem exists_isFamily (h : IsTimeChange φ φ') {f : verticalBundle M → TotalSpace F E}
    (hM : CobordismProgram.IsFamily n Ω M) (hf : IsBundleMap F M f)
    {Ω' : Set ((Fin d → ℝ) × ExtSimplex l)} (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ timeBase φ ⁻¹' Ω) :
    ∃ (M' : Set (Total r d l)) (f' : verticalBundle M' → TotalSpace F E),
      CobordismProgram.IsFamily n Ω' M' ∧ IsBundleMap F M' f' ∧
        bundleGraph f' = {z | z.1.1.2 ∈ Ω' ∧ timeGraph φ φ' z ∈ bundleGraph f} := by
  obtain ⟨hfc, hL⟩ := hf
  have mem : ∀ x ∈ timeTotal φ ⁻¹' M, ∀ v : (Fin r → ℝ) × (Fin d → ℝ), _ ↔ _ := fun x hx v =>
    h.mem_verticalSpace hM hx v
  let ψ : verticalBundle (timeTotal φ ⁻¹' M) → verticalBundle M := fun q =>
    ⟨(timeTotal φ q.1.1, (q.1.2.1, fun i => φ' i (q.1.1.2.1 i) q.1.1.2.2 * q.1.2.2 i)), q.2.1,
      (mem q.1.1 q.2.1 q.1.2).1 q.2.2⟩
  have hψ : Continuous ψ := by
    refine Continuous.subtype_mk ((h.continuous_timeTotal.comp
      (continuous_fst.comp continuous_subtype_val)).prodMk ((continuous_fst.comp
        (continuous_snd.comp continuous_subtype_val)).prodMk (continuous_pi fun i => ?_))) _
    have h1 : Continuous fun q : verticalBundle (timeTotal φ ⁻¹' M) =>
        (q.1.1.2.1 i, q.1.1.2.2) := by fun_prop
    exact ((h.continuous_deriv i).comp h1).mul (by fun_prop)
  have hf' : IsBundleMap F (timeTotal φ ⁻¹' M) (f ∘ ψ) := by
    refine ⟨hfc.comp hψ, fun x => ?_⟩
    obtain ⟨b, L, hLb⟩ := hL ⟨timeTotal φ x.1, x.2⟩
    let T : verticalSpace (timeTotal φ ⁻¹' M) x.1 ≃ₗ[ℝ] verticalSpace M (timeTotal φ x.1) :=
      { toFun := fun v => ⟨(v.1.1, fun i => φ' i (x.1.2.1 i) x.1.2.2 * v.1.2 i),
          (mem x.1 x.2 v.1).1 v.2⟩
        map_add' := fun v w => Subtype.ext (Prod.ext rfl (funext fun i => mul_add _ _ _))
        map_smul' := fun c v => Subtype.ext (Prod.ext rfl (funext fun i => mul_left_comm _ _ _))
        invFun := fun w => ⟨(w.1.1, fun i => (φ' i (x.1.2.1 i) x.1.2.2)⁻¹ * w.1.2 i),
          (mem x.1 x.2 _).2 (by
            have : (fun i => φ' i (x.1.2.1 i) x.1.2.2 *
                ((φ' i (x.1.2.1 i) x.1.2.2)⁻¹ * w.1.2 i)) = w.1.2 :=
              funext fun i => mul_inv_cancel_left₀ (h.pos i _ _).ne' _
            simpa only [this] using w.2)⟩
        left_inv := fun v => Subtype.ext (Prod.ext rfl (funext fun i =>
          inv_mul_cancel_left₀ (h.pos i _ _).ne' _))
        right_inv := fun w => Subtype.ext (Prod.ext rfl (funext fun i =>
          mul_inv_cancel_left₀ (h.pos i _ _).ne' _)) }
    exact ⟨b, T.trans L, fun v => hLb (T v)⟩
  obtain ⟨M', f', hM', hf'', hG⟩ := IsStructuredFamily.exists_inter (h.isFamily hM) hf' hΩ'
  rw [Set.inter_eq_right.2 hsub] at hM'
  refine ⟨M', f', hM', hf'', hG.trans (Set.ext fun z => and_comm.trans (and_congr_right
    fun _ => ⟨?_, ?_⟩))⟩
  · rintro ⟨q, rfl⟩
    exact ⟨ψ q, rfl⟩
  · rintro ⟨q, hq⟩
    have h1 : extendZero r q.1.1.1 = z.1.1.1 := congrArg (fun y => y.1.1.1) hq
    have h2 : q.1.1.2 = timeBase φ z.1.1.2 := congrArg (fun y => y.1.1.2) hq
    have h3 : extendZero r q.1.2.1 = z.1.2.1 := congrArg (fun y => y.1.2.1) hq
    have h4 : q.1.2.2 = fun i => φ' i (z.1.1.2.1 i) z.1.1.2.2 * z.1.2.2 i :=
      congrArg (fun y => y.1.2.2) hq
    have h5 : f q = z.2 := congrArg Prod.snd hq
    have hx : timeTotal φ (q.1.1.1, z.1.1.2) = q.1.1 := Prod.ext rfl h2.symm
    have hv : ((q.1.2.1, fun i => φ' i (z.1.1.2.1 i) z.1.1.2.2 * z.1.2.2 i) :
        (Fin r → ℝ) × (Fin d → ℝ)) = q.1.2 := Prod.ext rfl h4.symm
    have hxM : timeTotal φ (q.1.1.1, z.1.1.2) ∈ M := hx ▸ q.2.1
    refine ⟨⟨((q.1.1.1, z.1.1.2), (q.1.2.1, z.1.2.2)), hxM, (mem _ hxM _).2 ?_⟩, ?_⟩
    · show (_, fun i => φ' i (z.1.1.2.1 i) z.1.1.2.2 * z.1.2.2 i) ∈ _
      rw [hv, hx]
      exact q.2.2
    · refine Prod.ext (Prod.ext (Prod.ext h1 rfl) (Prod.ext h3 rfl)) ?_
      rw [← h5]
      exact congrArg f (Subtype.ext (Prod.ext hx hv))

end IsTimeChange

end HigherBord
