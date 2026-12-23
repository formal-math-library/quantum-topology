/-
Homeomorphisms of closed surfaces that act on the fundamental group as inner automorphisms.
-/
import Canon.Bridge.Proofs.Manifold.Isotopy
import Canon.Bridge.Proofs.Surface.StandardModelType
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Baer.Main
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Topology.IsotopyClasses

/-!
# Injectivity in the theorem of Dehn, Nielsen and Baer

A homeomorphism of a closed orientable surface of positive genus that induces an inner
automorphism of the fundamental group, at any base point and along any path, is isotopic to the
identity.

Route: the surface is carried to the model surface, the homeomorphism is isotoped to a
diffeomorphism, and Baer's theorem `Canon.Baer.isSmoothlyIsotopicToId_of_inner` applies.

## Main results

* `Surface.IsOfType.isotopicThrough_one_of_conj`
-/

open scoped Manifold ContDiff unitInterval
open FundamentalGroup Canon.HandlebodyProfile

noncomputable section

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X]

/-- An isotopy of homeomorphisms is an isotopy through the group of all homeomorphisms. -/
theorem IsotopicB.isotopicThrough_top {f g : X ≃ₜ X} (h : f.IsotopicB g) :
    IsotopicThrough ⊤ f g := by
  obtain ⟨F⟩ := h
  exact ⟨{ F with prop' := fun t => ⟨(F.prop' t).homeomorph _, trivial, rfl⟩ }⟩

/-- Homeomorphisms isotopic through a group are homotopic. -/
theorem IsotopicThrough.homotopic {G : Subgroup (X ≃ₜ X)} {f g : X ≃ₜ X}
    (h : IsotopicThrough G f g) : ContinuousMap.Homotopic (f : C(X, X)) (g : C(X, X)) := by
  obtain ⟨F⟩ := h
  exact ⟨F.toHomotopy⟩

/-- Isotopy to the identity is transported along a homeomorphism. -/
theorem IsotopicThrough.transfer {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) {f : X ≃ₜ X}
    {f' : Y ≃ₜ Y} (hf : ∀ x, f' (e x) = e (f x)) (h : IsotopicThrough ⊤ f' 1) :
    IsotopicThrough ⊤ f 1 := by
  obtain ⟨F, h0, h1, hF⟩ := isotopicThrough_iff.1 h
  refine isotopicThrough_iff.2 ⟨⟨fun p => e.symm (F (p.1, e p.2)), by fun_prop⟩, fun x => ?_,
    fun x => ?_, fun t => ?_⟩
  · simp [h0, hf]
  · simp [h1]
  · obtain ⟨k, -, hk⟩ := hF t
    exact ⟨(e.trans k).trans e.symm, trivial, fun x => by simp [hk]⟩

end Homeomorph

namespace Surface

variable {S : Type*} [TopologicalSpace S]

/-- A homeomorphism of the model surface of positive genus that acts as the identity at some base
point along some path is isotopic to the identity. -/
private theorem isotopicThrough_one_of_model {g : ℕ} (hg : 1 ≤ g)
    (f : Canon.HandlebodyProfile.Surface g ≃ₜ Canon.HandlebodyProfile.Surface g)
    {x : Canon.HandlebodyProfile.Surface g} (q : Path (f x) x)
    (h : ∀ a, fundamentalGroupMulEquivOfPath q
      (map (f : C(Canon.HandlebodyProfile.Surface g, Canon.HandlebodyProfile.Surface g)) x a) = a) :
    Homeomorph.IsotopicThrough ⊤ f 1 := by
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_areIsotopic f
  set d := Φ.toHomeomorph with hd
  have hfd : Homeomorph.IsotopicThrough ⊤ f d := hΦ.isotopicB.isotopicThrough_top
  obtain ⟨H⟩ := hfd.homotopic
  have key := Canon.Baer.isSmoothlyIsotopicToId_of_inner hg d ⟨Φ.contMDiff, Φ.symm.contMDiff⟩
    ((H.evalAt x).symm.trans q) fun a => by
      rw [fundamentalGroupMulEquivOfPath_trans, map_eq_mulEquivOfPath_evalAt H x a,
        fundamentalGroupMulEquivOfPath_symm_apply, h]
  obtain ⟨F, G, hF, hG, hGF, hFG, -, h0, h1⟩ := key
  have hFc : Continuous F := hF.continuous
  have hGc : Continuous G := hG.continuous
  refine hfd.trans (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => F (1 - (p.1 : ℝ), p.2), by fun_prop⟩, fun y => ?_, fun y => ?_, fun t => ?_⟩)
  · simp [h1]
  · simp [h0]
  · exact ⟨⟨⟨fun y => F (1 - (t : ℝ), y), fun y => G (1 - (t : ℝ), y), fun y => hGF _ y,
        fun y => hFG _ y⟩,
      hFc.comp (by fun_prop), hGc.comp (by fun_prop)⟩, trivial, fun _ => rfl⟩

/-- **Injectivity in the theorem of Dehn, Nielsen and Baer.** A homeomorphism of a closed
orientable surface of positive genus that induces an inner automorphism of the fundamental group
is isotopic to the identity. -/
theorem IsOfType.isotopicThrough_one_of_conj {g : ℕ} (hS : IsOfType S g 0 0) (hg : 1 ≤ g)
    (f : S ≃ₜ S) {x : S} (q : Path (f x) x) (b : FundamentalGroup S x)
    (h : ∀ a, fundamentalGroupMulEquivOfPath q (map (f : C(S, S)) x a) = MulAut.conj b a) :
    Homeomorph.IsotopicThrough ⊤ f 1 := by
  obtain ⟨e⟩ := hS.nonempty_homeomorph_closedModel
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (toPath b⁻¹)
  let f' := (e.symm.trans f).trans e
  have hf : ∀ y, f' (e y) = e (f y) := fun y => by simp [f']
  refine Homeomorph.IsotopicThrough.transfer e hf (isotopicThrough_one_of_model hg f'
    (((q.trans l).map e.continuous).cast (hf x) rfl) fun a => ?_)
  obtain ⟨c, rfl⟩ := (map_homeomorph_bijective e x).2 a
  have key : ∀ F₁ F₂ : C(S, Canon.HandlebodyProfile.Surface g), F₁ = F₂ → ∀ z
      (r : Path (F₂ x) z) (hx : F₁ x = F₂ x),
      fundamentalGroupMulEquivOfPath (r.cast hx rfl) (map F₁ x c) =
        fundamentalGroupMulEquivOfPath r (map F₂ x c) := by
    rintro F₁ _ rfl z r hx
    rfl
  have hcomp : ((f' : C(Canon.HandlebodyProfile.Surface g, Canon.HandlebodyProfile.Surface g))).comp
      (e : C(S, Canon.HandlebodyProfile.Surface g)) =
        (e : C(S, Canon.HandlebodyProfile.Surface g)).comp (f : C(S, S)) :=
    ContinuousMap.ext hf
  refine (congrArg _ (map_comp_apply _ _ x c).symm).trans ?_
  refine (key _ _ hcomp _ ((q.trans l).map e.continuous) (hf x)).trans ?_
  rw [map_comp_apply]
  refine (map_fundamentalGroupMulEquivOfPath (e : C(S, Canon.HandlebodyProfile.Surface g))
    (q.trans l)
    (map (f : C(S, S)) x c)).symm.trans (congrArg _ ?_)
  rw [fundamentalGroupMulEquivOfPath_trans, h, fundamentalGroupMulEquivOfPath_loop]
  have hb : fromPath (Path.Homotopic.Quotient.mk l) = b⁻¹ := by rw [hl]
  rw [hb, ← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]

end Surface
