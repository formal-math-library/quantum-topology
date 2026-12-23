/-
From rings that never turn back to graphs over the turn.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.GraphLink.RingLink

/-!
# From rings that never turn back to graphs over the turn

A link of rings that never turn back is tilted a little, so that its rings go forwards; then the
radial coordinates move straight to those of given graphs over the turn, and the turns to the
parameter.

## Main results

* `GraphLink.isIsotopicMatching_id_of_monotone`: the link is isotopic to the link of the graphs.
-/

noncomputable section

open Set Function
open scoped ContDiff

namespace Manifold3.GraphLink

variable {N d : ℕ} {Λ : SlotLayout d N} {fw : Fin d → Bool} {k c ε : ℝ} {β : Fin d × Fin 3 → ℝ}

/-- **A link of rings that never turn back is isotopic to any link of graphs over the turn**, the
names kept, if it is well inside the windows where the radial coordinate is negative. -/
theorem isIsotopicMatching_id_of_monotone (h : IsChartData Λ fw k c ε β) {θ ρ R : Fin N → ℝ → ℝ}
    (hp : ∀ p, IsRingPath Λ fw k c ε p (θ p) (ρ p)) (hmono : ∀ p, Monotone (θ p))
    (hwin : ∀ p s, ρ p s < 0 → ∃ b, |windowAcross (Λ.place (p, b)).1 (fw (Λ.place (p, b)).1) c
      (Λ.place (p, b)).2 (θ p s)| ≤ ε / 2)
    (hR : ∀ p, IsRingPath Λ fw k c ε p id (R p))
    {La Lb : Canon.Link} (ea : Fin N ≃ Fin La.numComponents)
    (ha : ∀ p, La.curve (ea p) = fun s => ringPoint Λ fw c ε p (θ p s) (ρ p s))
    (eb : Fin N ≃ Fin Lb.numComponents)
    (hb : ∀ p, Lb.curve (eb p) = fun s => ringPoint Λ fw c ε p s (R p s)) :
    La.IsIsotopicMatching Lb ea eb := by
  choose δ₀ hδ₀ htilt using fun p => (hp p).exists_tilt h (hmono p) (hwin p)
  obtain ⟨δ, hδ, hle⟩ : ∃ δ > 0, ∀ p, δ ≤ δ₀ p :=
    ⟨(insert 1 (Finset.univ.image δ₀)).min' (Finset.insert_nonempty _ _),
      (Finset.lt_min'_iff _ _).2 (by simp [hδ₀]), fun p => Finset.min'_le _ _ (by simp)⟩
  -- the turns after the tilt
  let θ₁ : Fin N → ℝ → ℝ := fun p s => (1 - δ) * θ p s + δ * (θ p 0 + s)
  have hp₁ : ∀ p, IsRingPath Λ fw k c ε p (θ₁ p) (ρ p) := fun p =>
    (htilt p δ ⟨hδ.le, hle p⟩).1
  have hθ₁ : ∀ p s, 0 < deriv (θ₁ p) s := fun p => (htilt p δ ⟨hδ.le, hle p⟩).2 hδ
  have hRθ : ∀ p, IsRingPath Λ fw k c ε p (θ₁ p) fun s => R p (θ₁ p s) := fun p =>
    (hR p).comp (hp₁ p).contDiff_turn (hp₁ p).turn_add_one
  obtain ⟨M₁, e₁, h₁⟩ := exists_link_ringPoint h hp₁ hθ₁
  obtain ⟨M₂, e₂, h₂⟩ := exists_link_ringPoint h hRθ hθ₁
  have hfst : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.1 := contDiff_fst
  have hsnd : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.2 := contDiff_snd
  -- the tilt
  have s₁ : La.IsIsotopicMatching M₁ ea e₁ := by
    refine isIsotopicMatching_ringPoint h
      (θ := fun u p s => (1 - u * δ) * θ p s + u * δ * (θ p 0 + s)) (ρ := fun _ => ρ)
      (fun p => ((contDiff_const.sub (hfst.mul contDiff_const)).mul
        ((hp p).contDiff_turn.comp hsnd)).add
          ((hfst.mul contDiff_const).mul (contDiff_const.add hsnd)))
      (fun p => (hp p).contDiff_radial.comp hsnd) (fun u hu p => ?_) (fun u hu => ?_)
      ea (fun p => ?_) e₁ (fun p => ?_)
    · exact (htilt p (u * δ) ⟨mul_nonneg hu.1 hδ.le,
        (mul_le_of_le_one_left hδ.le hu.2).trans (hle p)⟩).1
    · rcases hu.1.eq_or_lt with rfl | hu0
      · exact Or.inr ⟨La, ea, fun p => by simp [ha]⟩
      · exact Or.inl fun p => (htilt p (u * δ) ⟨mul_nonneg hu.1 hδ.le,
          (mul_le_of_le_one_left hδ.le hu.2).trans (hle p)⟩).2 (mul_pos hu0 hδ)
    · simp [ha]
    · simp [h₁, θ₁]
  -- the radial move
  have s₂ : M₁.IsIsotopicMatching M₂ e₁ e₂ := by
    refine isIsotopicMatching_ringPoint h (θ := fun _ => θ₁)
      (ρ := fun u p s => (1 - u) * ρ p s + u * R p (θ₁ p s))
      (fun p => (hp₁ p).contDiff_turn.comp hsnd)
      (fun p => ((contDiff_const.sub hfst).mul ((hp p).contDiff_radial.comp hsnd)).add
        (hfst.mul ((hRθ p).contDiff_radial.comp hsnd)))
      (fun u hu p => (hp₁ p).combine (hRθ p) hu) (fun u _ => Or.inl hθ₁)
      e₁ (fun p => ?_) e₂ (fun p => ?_)
    · simp [h₁]
    · simp [h₂]
  -- the parameter
  have s₃ : M₂.IsIsotopicMatching Lb e₂ eb := by
    refine isIsotopicMatching_ringPoint h (θ := fun u p s => (1 - u) * θ₁ p s + u * s)
      (ρ := fun u p s => R p ((1 - u) * θ₁ p s + u * s))
      (fun p => ((contDiff_const.sub hfst).mul ((hp₁ p).contDiff_turn.comp hsnd)).add
        (hfst.mul hsnd))
      (fun p => (hR p).contDiff_radial.comp
        (((contDiff_const.sub hfst).mul ((hp₁ p).contDiff_turn.comp hsnd)).add (hfst.mul hsnd)))
      (fun u _ p => (hR p).comp
        ((contDiff_const.mul (hp₁ p).contDiff_turn).add (contDiff_const.mul contDiff_id))
        fun s => by rw [(hp₁ p).turn_add_one]; ring)
      (fun u hu => Or.inl fun p s => ?_) e₂ (fun p => ?_) eb (fun p => ?_)
    · have hd : HasDerivAt (fun s => (1 - u) * θ₁ p s + u * s)
          ((1 - u) * deriv (θ₁ p) s + u * 1) s :=
        ((((hp₁ p).contDiff_turn.differentiable (by simp)) s).hasDerivAt.const_mul (1 - u)).add
          ((hasDerivAt_id s).const_mul u)
      show 0 < deriv (fun s => (1 - u) * θ₁ p s + u * s) s
      rw [hd.deriv]
      rcases hu.2.eq_or_lt with rfl | hu1
      · simp
      · linarith [mul_pos (sub_pos.2 hu1) (hθ₁ p s), hu.1]
    · simp [h₂]
    · simp [hb]
  exact (s₁.trans s₂).trans s₃

end Manifold3.GraphLink
