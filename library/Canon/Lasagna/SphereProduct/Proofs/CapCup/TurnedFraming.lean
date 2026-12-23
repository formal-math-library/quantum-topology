/-
Framed links with framings joined by transverse segments.
-/
import Canon.Bridge.Proofs.Lasagna.Twist.Ignores
import Canon.Lasagna.SphereProduct.Proofs.CapCup.FiniteDimension
import Canon.Lemmas.Lasagna.Twist.Base.FlatCylinder
import Canon.Lemmas.Lasagna.Twist.Handle.EndField
import Canon.Lemmas.Lasagna.Twist.Handle.SmoothField
import Canon.Lemmas.FurtherNotions.Models.Discs.HalfTurn

/-!
# Turned framings

A cylinder over a framed link whose framing is turned on its way out and turned back is cut along
the link with the turned framing.  The inner part acts injectively, as the whole cylinder acts as
the identity, and it carries dots to dots.  So the homologies of a link with two framings joined by
transverse segments are isomorphic.

## Main result

* `StatementNotions.exists_turnedFraming`: the isomorphism.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Module
open Lasagna

noncomputable section

namespace StatementNotions

attribute [local instance] optionOrder

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {K K' : SphereLink}

/-- **A turn of the framing.**  The cylinder over a link which turns its framing to another one,
joined to it by transverse segments, acts injectively, if the algebra ignores the framing of the
link. -/
theorem exists_turn {R : Type} [CommRing R] {N : ℕ} (A : Theory.{0} R N) (hI : A.IgnoresFraming K)
    (ht : K'.tangents = K.tangents)
    (hseg : ∀ v ∈ K.framing, ∀ v' ∈ K'.framing, ∀ u ∈ K.tangents, v.proj = u.proj →
      v'.proj = u.proj → ∀ s ∈ Icc (0 : ℝ) 1, ∀ c : ℝ,
        (1 - s) • sphereVec v + s • sphereVec v' ≠ c • sphereVec u) :
    ∃ D : Diagram (fun _ : Unit => K) K', Injective (A.totalMap D) ∧
      (∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = (1 / 2 : ℝ) • p) ∧
      D.surface.carrier = K.cone (1 / 2) := by
  have hr : (0 : ℝ) < 1 / 3 := by norm_num
  have hrρ : (1 / 3 : ℝ) < 2 / 3 := by norm_num
  have hcar : K'.carrier = K.carrier := by rw [OrientedFramedLink.carrier, ht]; rfl
  -- the framings along the rays
  have key : ∀ J : SphereLink, ∃ (O : Set E4) (u : E4 → E4), IsOpen O ∧ ContDiffOn ℝ ∞ u O ∧
      J.cone (1 / 3) ⊆ O ∧ ∀ v ∈ J.framing, ∀ t ∈ Icc (1 / 3 : ℝ) 1,
        u (t • (v.proj : E4)) = t • sphereVec v := by
    intro J
    obtain ⟨C, -, -, hn, -⟩ := exists_coneDiagram J hr (by norm_num)
    obtain ⟨n, -, hnn, -⟩ := C.surface.exists_framingField
    obtain ⟨O, u, hO, hu, hOu⟩ := J.exists_rayField
    refine ⟨O, u, hO, hu, ?_, fun v hv t ht => ?_⟩
    · rintro _ ⟨q, hq, t, ht, rfl⟩
      exact (hOu q hq t (hr.trans_le ht.1)).1
    · obtain ⟨-, w, hw, hwv, e⟩ := hOu _ (J.proj_mem_carrier_of_mem_framing hv) t
        (hr.trans_le ht.1)
      rw [e, ← Surface.field_eq_of_mem_normal hnn (hn.superset ⟨v, hv, t, ht, rfl⟩),
        ← Surface.field_eq_of_mem_normal hnn (hn.superset ⟨w, hw, t, ht, rfl⟩), hwv]
  obtain ⟨O, u, hO, hu, hOK, hval⟩ := key K
  obtain ⟨O', u', hO', hu', hOK', hval'⟩ := key K'
  obtain ⟨C, hb, hc, hn, hfr⟩ := exists_coneDiagram K hr (by norm_num)
  have hcone : K'.cone (1 / 3) = K.cone (1 / 3) := by
    ext x
    exact exists_congr fun q => by rw [hcar]
  let b : E4 → ℝ := fun x => 1 - 9 * (‖x‖ - 2 / 3) ^ 2
  let w : E4 → E4 := fun x => (1 - b x) • u x + b x • u' x
  have hb01 : ∀ (p : S3) (t : ℝ), t ∈ Icc (1 / 3 : ℝ) 1 → b (t • (p : E4)) ∈ Icc (0 : ℝ) 1 := by
    intro p t ht
    simp only [b, norm_smul_sphere (hr.le.trans ht.1)]
    constructor <;> nlinarith [ht.1, ht.2]
  have hW : IsOpen (O ∩ O' ∩ {0}ᶜ) := (hO.inter hO').inter isOpen_compl_singleton
  have hws : ContDiffOn ℝ ∞ w (O ∩ O' ∩ {0}ᶜ) := by
    have hbs : ContDiffOn ℝ ∞ b (O ∩ O' ∩ {0}ᶜ) := fun x hx =>
      (contDiffAt_const.sub (contDiffAt_const.mul
        (((contDiffAt_norm ℝ hx.2).sub contDiffAt_const).pow 2))).contDiffWithinAt
    exact ((contDiffOn_const.sub hbs).smul (hu.mono fun x hx => hx.1.1)).add
      (hbs.smul (hu'.mono fun x hx => hx.1.2))
  have hCW : C.surface.carrier ⊆ O ∩ O' ∩ {0}ᶜ := by
    intro x hx
    rw [hc] at hx
    refine ⟨⟨hOK hx, hOK' (hcone ▸ hx)⟩, ?_⟩
    obtain ⟨p, -, t, ht, rfl⟩ := hx
    exact smul_ne_zero (hr.trans_le ht.1).ne' (ne_zero_of_mem_unit_sphere p)
  have htr : ∀ q ∈ C.surface.frames,
      w q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
    intro q hq hmem
    rw [hfr] at hq
    obtain ⟨v, hv, t, ht, α, β, γ, δ, -, rfl⟩ := hq
    have hp : v.proj ∈ K.carrier := ⟨v, hv, rfl⟩
    obtain ⟨v₁, hv₁, h₁⟩ := K.exists_mem_framing hp
    obtain ⟨v₂, hv₂, h₂⟩ := K'.exists_mem_framing (hcar ▸ hp)
    obtain ⟨x, y, e⟩ := Submodule.mem_span_pair.1 hmem
    have ht0 := hr.trans_le ht.1
    have e₁ : w (t • (v.proj : E4)) = t • ((1 - b (t • (v.proj : E4))) • sphereVec v₁ +
        b (t • (v.proj : E4)) • sphereVec v₂) := by
      have e₁ := hval v₁ hv₁ t ht
      have e₂ := hval' v₂ hv₂ t ht
      rw [h₁] at e₁
      rw [h₂] at e₂
      simp only [w, e₁, e₂]
      module
    replace e : (x * α + y * γ) • (v.proj : E4) + (x * β + y * δ) • sphereVec v =
        w (t • (v.proj : E4)) := by
      rw [← e]
      module
    have h0 : x * α + y * γ = 0 := by
      have h := congrArg (inner ℝ (v.proj : E4)) (e.trans e₁)
      have i₁ := inner_sphereVec v₁
      have i₂ := inner_sphereVec v₂
      rw [h₁] at i₁
      rw [h₂] at i₂
      simpa [inner_add_right, inner_smul_right, inner_sphereVec, i₁, i₂] using h
    rw [h0, zero_smul, zero_add, e₁] at e
    refine hseg v₁ hv₁ v₂ hv₂ v hv h₁ h₂ _ (hb01 v.proj t ht) ((x * β + y * δ) / t)
      (smul_right_injective E4 ht0.ne' ?_)
    simp only
    rw [← e, smul_smul, mul_div_cancel₀ _ ht0.ne']
  -- the turned cylinder
  have hcl : IsClosed C.surface.carrier := C.surface.isClosed_carrier_and_boundary_subset.1
  obtain ⟨m, hms, hm⟩ := C.surface.exists_partner (hws.continuousOn.mono hCW) htr
  obtain ⟨M, hMs, hMw, -⟩ := hm.exists_smoothed hms.continuous.continuousOn hcl hW hCW hws
    fun q hq _ => hm q hq
  have hframe : ∀ q ∈ C.surface.frames, q.1.proj ∈ C.surface.carrier := fun q hq =>
    (C.surface.proj_mem_carrier_of_mem_frames hq).1
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := C.surface.exists_field hMs fun q hq => by
    rw [hMw (hframe q hq)]
    exact htr q hq
  obtain ⟨G, hGb, rfl⟩ := C.exists_withSurface S hSc hSb hSf fun v hv hvb => by
    rw [hSn]
    have hx := C.surface.proj_mem_carrier_of_mem_normal hv
    refine ⟨v.proj, hx, Bundle.TotalSpace.ext rfl (heq_of_eq ((hMw hx).trans ?_))⟩
    rw [hn] at hv
    obtain ⟨v, hv, t, ht, rfl⟩ := hv
    have hb0 : b (t • (v.proj : E4)) = 0 := by
      rcases norm_eq_of_mem_boundary hr.le hb hvb with h | h <;>
      · simp only [b]
        rw [h]
        norm_num
    simp only [w, hb0, hval v hv t ht, sub_zero, zero_smul, add_zero, one_smul]
  have h3 : (2 / 3 : ℝ) ∈ Icc (1 / 3 : ℝ) 1 := by norm_num
  have hM : G.surface.Crosses (Ball.affine 0 (2 / 3) (hr.trans hrρ)) K' := by
    refine Surface.crosses_centred _ (fun p => ?_) (fun v hv => ?_) fun v hv => ?_
    · rw [hSc, hc, hcar]
      exact smul_mem_cone_iff hr h3 p
    · rw [hSf, hfr]
      exact ⟨v, ht ▸ hv, 2 / 3, h3, 1, 0, 0, 2 / 3, by norm_num, by simp⟩
    · rw [hSn]
      have hx : (2 / 3 : ℝ) • (v.proj : E4) ∈ C.surface.carrier :=
        hc ▸ ⟨_, hcar ▸ K'.proj_mem_carrier_of_mem_framing hv, 2 / 3, h3, rfl⟩
      refine ⟨_, hx, Bundle.TotalSpace.ext rfl (heq_of_eq ?_)⟩
      have hb1 : b ((2 / 3 : ℝ) • (v.proj : E4)) = 1 := by
        simp only [b, norm_smul_sphere (hr.le.trans h3.1), sub_self]
        norm_num
      simp only [hMw hx, w, hb1, hval' v hv _ h3, sub_self, zero_smul, zero_add, one_smul]
      rfl
  obtain ⟨D, hD, hDb, hDc⟩ := exists_cutCone A hI hr hrρ (by norm_num) (hGb ▸ hb) (hSc.trans hc) hM
  have h2 : (1 / 3 : ℝ) / (2 / 3) = 1 / 2 := by norm_num
  exact ⟨D, hD, h2 ▸ hDb, h2 ▸ hDc⟩

/-- **Turned framings.**  A link with two framings joined by transverse segments has isomorphic
homologies: there is a cylinder from the one to the other that acts bijectively. -/
theorem exists_turnedFraming {k : Type} [Field k] [CharZero k] {A : Theory.{0} k 2}
    (hA : A.IsKhRTwo) (ht : K'.tangents = K.tangents)
    (hseg : ∀ v ∈ K.framing, ∀ v' ∈ K'.framing, ∀ u ∈ K.tangents, v.proj = u.proj →
      v'.proj = u.proj → ∀ s ∈ Icc (0 : ℝ) 1, ∀ c : ℝ,
        (1 - s) • sphereVec v + s • sphereVec v' ≠ c • sphereVec u) :
    ∃ D : Diagram (fun _ : Unit => K) K', Bijective (A.totalMap D) ∧
      (∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = (1 / 2 : ℝ) • p) ∧
      D.surface.carrier = K.cone (1 / 2) := by
  obtain ⟨D, hD, hb, hc⟩ := exists_turn A (hA.ignoresFraming K) ht hseg
  obtain ⟨D', hD', -⟩ := exists_turn A (hA.ignoresFraming K') ht.symm
    fun v hv v' hv' u hu h h' s hs c e => hseg v' hv' v hv u (ht ▸ hu) h' h (1 - s)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ c (by rw [← e]; module)
  have := hA.finiteDimensional_space K
  have := hA.finiteDimensional_space K'
  exact ⟨D, ⟨hD, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    ((LinearMap.finrank_le_finrank_of_injective hD).antisymm
      (LinearMap.finrank_le_finrank_of_injective hD'))).1 hD⟩, hb, hc⟩

end StatementNotions

end
