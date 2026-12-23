/-
Turning over a picture at a node, to change the twist of the edge into it.
-/
import Canon.Bridge.Proofs.Clasper.RootedSlab.NodeFields
import Canon.Lemmas.Clasper.RootedSlab.ExchangeTurn
import Canon.Lemmas.Clasper.EdgeTree

/-!
# Turning over a rooted picture

The half turn about the real axis keeps the regions of a rooted picture and the standard tube up
to the direction of its parameters, so it carries rooted pictures to rooted pictures.  It changes
the twist of the edge into a node, and conjugates the squeeze of the plane there.

## Main results

* `Clasper.RootedSlab.exists_turn_productChart`: turning a product chart over.
* `Clasper.RootedSlab.IsRootPicture.turn`: turning a picture over.
* `Clasper.RootedSlab.IsRootPicture.turnNode`: from an untwisted edge to a twisted one.
* `Clasper.RootedSlab.exists_conjSqueeze`: the conjugate of a squeeze.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Clasper.RootedSlab

/-- Conjugation keeps the band. -/
theorem conj_mem_band {ζ : ℂ} (h : ζ ∈ band) : (starRingEnd ℂ) ζ ∈ band :=
  ⟨by simpa using h.1, by simpa using h.2.1, by simpa using h.2.2⟩

/-- Conjugation keeps the hole of the root. -/
theorem conj_mem_hole {ζ : ℂ} (h : ζ ∈ hole) : (starRingEnd ℂ) ζ ∈ hole := by
  refine ⟨?_, by simpa using h.2⟩
  rw [show (starRingEnd ℂ) ζ - 1 = (starRingEnd ℂ) (ζ - 1) by simp, RCLike.norm_conj]
  exact h.1

/-- Conjugation keeps the outside of the disc and the band of the root. -/
theorem conj_mem_outer {ζ : ℂ} (h : ζ ∈ outer) : (starRingEnd ℂ) ζ ∈ outer := by
  refine ⟨?_, fun hb => h.2 (by simpa using conj_mem_band hb)⟩
  rw [show (starRingEnd ℂ) ζ - 1 = (starRingEnd ℂ) (ζ - 1) by simp, RCLike.norm_conj]
  exact h.1

/-- Turning over keeps the column. -/
theorem turnOver_mem_column {p : ℝ × ℂ} (h : p ∈ column) : turnOver p ∈ column := by
  refine ⟨by simpa [turnOver] using h.1, h.2.imp (fun h' => ?_) conj_mem_band⟩
  show ‖(starRingEnd ℂ) p.2 - 1‖ ≤ _
  rwa [show (starRingEnd ℂ) p.2 - 1 = (starRingEnd ℂ) (p.2 - 1) by simp, RCLike.norm_conj]

/-- Conjugation as a diffeomorphism of the plane. -/
def conjPlane : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ := Complex.conjCLE.toDiffeomorph

/-- Conjugation as a diffeomorphism is conjugation. -/
theorem conjPlane_apply (ζ : ℂ) : conjPlane ζ = (starRingEnd ℂ) ζ := rfl

/-- Conjugating a map of the plane on one side changes the sign of its Jacobian. -/
theorem det_fderiv_conj_comp {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    (fderiv ℝ (fun x => (starRingEnd ℂ) (g x)) z).det = -(fderiv ℝ g z).det := by
  have h : HasFDerivAt (fun x => Complex.conjCLE (g x))
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ g z)) z :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z hg.hasFDerivAt
  rw [show (fun x => (starRingEnd ℂ) (g x)) = fun x => Complex.conjCLE (g x) from rfl, h.fderiv,
    ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
    show LinearMap.det ((Complex.conjCLE : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = -1 from Complex.det_conjAe]
  simp [ContinuousLinearMap.det]

/-- **Turning a product chart over.** -/
theorem exists_turn_productChart (Θ : ProductChart) :
    ∃ Θ' : ProductChart, (∀ ζ, Θ'.plane ζ = (starRingEnd ℂ) (Θ.plane ζ)) ∧
      ∀ x, Θ'.map x = turn true (Θ.map x) := by
  refine ⟨⟨Θ.height.trans (ContinuousLinearEquiv.neg ℝ).toDiffeomorph, Θ.plane.trans conjPlane,
    fun ζ z => ?_, fun r hr => ?_⟩, fun ζ => rfl, fun x => rfl⟩
  · have hd := Θ.pos ζ z
    have h1 : deriv (fun y => -Θ.height y) z = -deriv Θ.height z := deriv.fun_neg
    have h2 : LinearMap.det (fderiv ℝ (fun x => (starRingEnd ℂ) (Θ.plane x)) ζ : ℂ →ₗ[ℝ] ℂ) =
        -LinearMap.det (fderiv ℝ Θ.plane ζ : ℂ →ₗ[ℝ] ℂ) :=
      det_fderiv_conj_comp (Θ.plane.contMDiff.contDiff.differentiable (by simp) ζ)
    show 0 < deriv (fun y => -Θ.height y) z *
      LinearMap.det (fderiv ℝ (fun x => (starRingEnd ℂ) (Θ.plane x)) ζ : ℂ →ₗ[ℝ] ℂ)
    rw [h1, h2, neg_mul_neg]
    exact hd
  · obtain ⟨z, hz, e⟩ := Θ.covers (-r) (by rwa [abs_neg])
    exact ⟨z, hz, show -Θ.height z = r by linarith⟩

/-- **Turning a rooted picture over.**  The root keeps its tube, with both parameters reversed,
and the other tubes `τ'` are the turned ones. -/
theorem IsRootPicture.turn {ι : Type*} {k : ℕ} {τ τ' : ι → ℝ × ℂ → ℝ × ℂ} {r : ι} {Z : Set ℂ}
    {f : ℝ × ℂ → ℝ × ℂ} (h : IsRootPicture k τ r Z f) (hr : τ' r = stdTube)
    (hτ : ∀ x, x ≠ r → τ' x = Clasper.turn true ∘ τ x) :
    IsRootPicture k τ' r ((starRingEnd ℂ) '' Z)
      (Clasper.turn true ∘ f ∘ Clasper.turn true) := by
  classical
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ (Clasper.turn true) :=
    (contDiff_turn true).contMDiff
  have hinj := turn_injective true
  have hTT : ∀ p : ℝ × ℂ, Clasper.turn true (Clasper.turn true p) = p := turn_turn true
  set sgn : ι → Bool := fun x => decide (x = r) with hsgn
  have hκ : (fun x p => Clasper.turn true (τ x (Clasper.turn (sgn x) p))) = τ' := by
    funext x p
    rcases eq_or_ne x r with rfl | hx
    · rw [hr, h.root, hsgn]
      simp only [decide_true]
      rw [turn_stdTube, hTT]
    · rw [hτ x hx, hsgn]
      simp [hx, Clasper.turn]
  refine ⟨?_, hr, fun x hx t w hw => ?_, h.finite.image _, ?_, fun x t w hw => ?_, ?_, ?_⟩
  · obtain ⟨ν, T, hT, hTc⟩ := h.exchange
    have hm := hT.map (o' := stdOr) hsm hinj fun p => preservesAt_turn true p
    have hf : extend (Clasper.turn true) (Clasper.turn true ∘ f) id =
        Clasper.turn true ∘ f ∘ Clasper.turn true := by
      funext p
      conv_lhs => rw [← hTT p]
      rw [hinj.extend_apply]
      rfl
    rw [hf] at hm
    refine ⟨_, Clasper.turn true '' T, hm.turn_congr sgn fun x t w _ => ?_, ?_⟩
    · rw [← hκ]
      rfl
    · rintro _ ⟨q, hq, rfl⟩
      exact turnOver_mem_column (hTc hq)
  · rw [hτ x hx]
    exact conj_mem_band (h.branch x hx t w hw)
  · rintro _ ⟨ζ, hζ, rfl⟩
    exact conj_mem_band (h.subset_band hζ)
  · rintro ⟨ζ, hζ, e⟩
    rw [← hκ] at e
    have e' : ζ = (τ x (Clasper.turn (sgn x) (t, w))).2 :=
      (starRingEnd ℂ).injective (e.trans rfl)
    exact h.avoid x (Clasper.turn (sgn x) (t, w)).1 (Clasper.turn (sgn x) (t, w)).2
      (by rwa [norm_turn_snd]) (e' ▸ hζ)
  all_goals
    intro Θ n p X hp hZ hX
    obtain ⟨Θ', hpl, hmap⟩ := exists_turn_productChart Θ
    set p' : Fin n → ℂ := fun i => (starRingEnd ℂ) (p i) with hp'
    have hX' : IsPicture Θ' f p' X := by
      refine ⟨fun i => by rw [hpl, hX.1 i], fun i => ?_⟩
      rw [show Θ'.map = Clasper.turn true ∘ Θ.map from funext hmap, image_comp, hX.2 i,
        image_comp (Clasper.turn true) Θ.map]
      simp only [image_image, comp_apply, hTT]
    have hZ' : Z ⊆ range p' := fun ζ hζ => by
      obtain ⟨i, hi⟩ := hZ (mem_image_of_mem _ hζ)
      exact ⟨i, by simp [hp', hi]⟩
  · refine h.congruent Θ' n p' X ?_ hZ' hX'
    rintro _ ⟨i, rfl⟩
    rcases hp (mem_range_self i) with (⟨ζ, hζ, e⟩ | hh) | ho
    · exact Or.inl (Or.inl (by simpa [hp', ← e] using hζ))
    · exact Or.inl (Or.inr (conj_mem_hole hh))
    · exact Or.inr (conj_mem_outer ho)
  · refine h.isotopic Θ' n p' X ?_ hZ' hX'
    rintro _ ⟨i, rfl⟩
    rcases hp (mem_range_self i) with ⟨ζ, hζ, e⟩ | ho
    · exact Or.inl (by simpa [hp', ← e] using hζ)
    · exact Or.inr (conj_mem_outer ho)

/-- The twisted flip of the plane is the conjugate of the untwisted one. -/
theorem stdFlip_true_snd (u : ℂ) :
    (stdFlip true ((0 : ℝ), u)).2 = (starRingEnd ℂ) (stdFlip false ((0 : ℝ), u)).2 := by
  simp [stdFlip, map_sub, map_div₀, Complex.conj_ofNat]

variable {A B : Type*} {τA : A → ℝ × ℂ → ℝ × ℂ} {τB : B → ℝ × ℂ → ℝ × ℂ} {ZA ZB : Set ℂ}

/-- **From an untwisted edge to a twisted one.**  A picture at a node along an untwisted edge,
squeezed by the conjugate of `σ`, turns over to the picture along the twisted edge squeezed by
`σ`. -/
theorem IsRootPicture.turnNode {k : ℕ} {σ σc : ℂ → ℂ}
    (hσc : ∀ z, σc z = (starRingEnd ℂ) (σ ((starRingEnd ℂ) z))) {f : ℝ × ℂ → ℝ × ℂ}
    (h : IsRootPicture k (nodeTubes σc false τA τB) none (nodeLines σc false ZA ZB) f) :
    IsRootPicture k (nodeTubes σ true τA τB) none (nodeLines σ true ZA ZB)
      (Clasper.turn true ∘ f ∘ Clasper.turn true) := by
  have hflip : ∀ p : ℝ × ℂ, stdFlip true p = Clasper.turn true (stdFlip false p) := fun p => by
    rw [stdFlip_eq_turn, turn_stdFlip true true false p]
    simp
  have hmap : ∀ j p, nodeMap σ true j p = Clasper.turn true (nodeMap σc false j p) := by
    intro j p
    refine Prod.ext ?_ ?_
    · simp [nodeMap, hflip, Clasper.turn, turnOver]
    · simp [nodeMap, hflip, Clasper.turn, turnOver, hσc]
  have hZ : nodeLines σ true ZA ZB = (starRingEnd ℂ) '' nodeLines σc false ZA ZB := by
    simp only [nodeLines, image_image, hσc, stdFlip_true_snd, Complex.conj_conj]
  rw [hZ]
  refine h.turn rfl fun x hx => ?_
  rcases x with _ | _ | y | y
  · exact absurd rfl hx
  all_goals exact funext fun p => hmap _ _

/-- **The conjugate of a squeeze** of a node is one. -/
theorem exists_conjSqueeze {σ : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ}
    (hdet : ∀ z, 0 < (fderiv ℝ σ z).det) (hid : ∀ z : ℂ, z.re ≤ 306 / 100 → σ z = z)
    (hband : MapsTo σ nodeContent band) :
    ∃ σc : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ,
      (∀ z, σc z = (starRingEnd ℂ) (σ ((starRingEnd ℂ) z))) ∧
      (∀ z, 0 < (fderiv ℝ σc z).det) ∧ (∀ z : ℂ, z.re ≤ 306 / 100 → σc z = z) ∧
      MapsTo σc nodeContent band := by
  refine ⟨(conjPlane.trans σ).trans conjPlane, fun z => rfl, fun z => ?_, fun z hz => ?_,
    fun z hz => ?_⟩
  · have hσd := σ.contMDiff.contDiff.differentiable (by simp) ((starRingEnd ℂ) z)
    have hcd : DifferentiableAt ℝ (fun x : ℂ => (starRingEnd ℂ) x) z :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiableAt
    show 0 < (fderiv ℝ (fun x => (starRingEnd ℂ) (σ ((starRingEnd ℂ) x))) z).det
    rw [det_fderiv_conj_comp (g := fun x => σ ((starRingEnd ℂ) x)) (hσd.comp z hcd),
      show (fun x => σ ((starRingEnd ℂ) x)) = σ ∘ fun x : ℂ => (starRingEnd ℂ) x from rfl,
      fderiv_comp z hσd hcd, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp]
    have hc : LinearMap.det (fderiv ℝ (fun x : ℂ => (starRingEnd ℂ) x) z : ℂ →ₗ[ℝ] ℂ) = -1 := by
      rw [show fderiv ℝ (fun x : ℂ => (starRingEnd ℂ) x) z = (Complex.conjCLE : ℂ →L[ℝ] ℂ) from
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).fderiv]
      exact Complex.det_conjAe
    rw [hc, mul_neg, mul_one, neg_neg]
    exact hdet _
  · show (starRingEnd ℂ) (σ ((starRingEnd ℂ) z)) = z
    rw [hid _ (by simpa using hz), Complex.conj_conj]
  · refine conj_mem_band (hband (show (starRingEnd ℂ) z ∈ nodeContent from ?_))
    rw [mem_nodeContent_iff] at hz ⊢
    have e : (26 / 5 : ℂ) - (starRingEnd ℂ) z = (starRingEnd ℂ) (26 / 5 - z) := by
      simp [map_sub, map_div₀, Complex.conj_ofNat]
    rw [e]
    exact conj_mem_slotContent hz

end Clasper.RootedSlab
