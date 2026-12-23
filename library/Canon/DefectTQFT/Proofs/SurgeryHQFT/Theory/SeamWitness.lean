/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.EndShear
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Regular.EndTracks
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.GraphMap
import Canon.Lemmas.Bordism.EndsEmbedding

/-!
# Regular systems with a prescribed track on the incoming end

An oriented system with differentiable free faces and matching marked points is made regular by a
homeomorphism that is on the ends the last map of smoothing tracks.  A track on the incoming end
that makes the germs of the free faces there smooth may be prescribed.

## Main results

* `DefectTQFT.TetraSystem.DualData.exists_regular_witness`.
* `DefectTQFT.TetraSystem.DualData.exists_regular_witness_inTrack`.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff
open BordismB DGGPR Manifold

noncomputable section

universe v u

namespace DefectTQFT.TetraSystem.DualData

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {S S' : DecoratedSurface C}
  {V : BordismB S.surface S'.surface}
  {T : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)} {d : T.DualData C}

omit [Category.{v} C] [MonoidalCategory C] in
/-- A map of the incoming end that fixes the start of a free leg with derivative the identity
keeps its framed end. -/
private theorem legFrame_one_eq_of_germ
    {R R' : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    {a : Fin R.card × Fin 4} {a' : Fin R'.card × Fin 4} {g : ℝ × ℝ → S.surface.carrier}
    {u : S.surface.carrier → S.surface.carrier}
    (hgz : ∀ᶠ z : ℝ × ℝ in 𝓝 0, R.chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g z))
    (hev : ∀ᶠ z : ℝ × ℝ in 𝓝 0, R'.chart a'.1 (inward a'.2 z.1 z.2 0) = V.inEnd (u (g z)))
    (hgd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g 0)
    (hud : MDifferentiableAt (𝓡 2) (𝓡 2) u (g 0)) (hup : u (g 0) = g 0)
    (hid : ∀ x : EuclideanSpace ℝ (Fin 2),
      (mfderiv (𝓡 2) (𝓡 2) u (g 0) x : EuclideanSpace ℝ (Fin 2)) = x) :
    R'.legFrame a' 1 = R.legFrame a 1 := by
  have hE0 : MDifferentiable (𝓡 2) (𝓡∂ (2 + 1)) V.inEnd :=
    V.contMDiff_inEnd.mdifferentiable (by simp)
  refine (legFrame_one (f := V.inEnd ∘ u ∘ g) hev).trans (Eq.trans ?_
    (legFrame_one (f := V.inEnd ∘ g) hgz).symm)
  rw [tangentMap_comp_at _ (hE0 _) (hud.comp _ hgd), tangentMap_comp_at _ (hE0 _) hgd]
  exact congrArg _ (Manifold.tangentBundle_ext hup
    ((mfderiv_comp_apply (0 : ℝ × ℝ) (g := u) hud hgd _).trans (hid _)))

omit [Category.{v} C] [MonoidalCategory C] in
/-- A system carried twice is oriented as the system carried by the composite. -/
private theorem isOriented_map_trans {R : TetraSystem V.carrier ((𝓡∂ (2 + 1)).boundary V.carrier)}
    {e χ : V.carrier ≃ₜ V.carrier}
    {hB : e '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    {hχ : χ '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier}
    (hB' : e.trans χ '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
    (h : ((R.map e hB).map χ hχ).IsOriented V.orientation) :
    (R.map (e.trans χ) hB').IsOriented V.orientation := by
  have hc : (R.map (e.trans χ) hB').chain = ((R.map e hB).map χ hχ).chain :=
    Finset.sum_congr rfl fun t _ => rfl
  unfold IsOriented
  rw [hc]
  exact h

variable (hT : T.IsOriented V.orientation)
  (hfree : ∀ a, T.mate a = none →
    (∃ g₀ : ℝ × ℝ → S.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g₀ z)) ∨
    ∃ g₀ : ℝ × ℝ → S'.surface.carrier, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) 1 g₀ 0 ∧
      Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) g₀ 0) ∧
      ∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g₀ z))
  (hd : d.MarksMatch)

include hT hfree hd

/-- A regular system with matching marked points, by tracks on the ends. -/
theorem exists_regular_witness :
    ∃ (E : V.carrier ≃ₜ V.carrier)
      (hE : E '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
      (q : ℝ → S.surface.carrier → S.surface.carrier)
      (q' : ℝ → S'.surface.carrier → S'.surface.carrier),
      IsSmoothingTrack S q ∧ IsSmoothingTrack S' q' ∧ (T.map E hE).IsRegular ∧
        (d.map E hE).MarksMatch ∧ (∀ y, E (V.inEnd y) = V.inEnd (q 1 y)) ∧
        ∀ y, E (V.outEnd y) = V.outEnd (q' 1 y) := by
  obtain ⟨e, hB, q, q', hq, hq', hin, hout, hor, hleg, hsm⟩ :=
    exists_smoothing_tracks hT hfree hd.bottom hd.top
  obtain ⟨E, hE, hR, hM, hi, ho⟩ := exists_regular_marksMatch (d := d) hin hout (hor _ hT) hsm
    (hd.map_of_legFrame_eq e hB hleg)
  exact ⟨E, hE, q, q', hq, hq', hR, hM, hi, ho⟩

/-- **A prescribed track on the incoming end.**  A track that makes the germs of the free faces
on the incoming end smooth is the last map there of a homeomorphism that makes the system
regular. -/
theorem exists_regular_witness_inTrack {w : ℝ → S.surface.carrier → S.surface.carrier}
    (hw : IsSmoothingTrack S w)
    (hseam : ∀ a, T.mate a = none → ∀ g₀ : ℝ × ℝ → S.surface.carrier,
      (∀ᶠ z : ℝ × ℝ in 𝓝 0, T.chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g₀ z)) →
      ∃ γ : ℝ × ℝ → S.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ γ 0 ∧
        ∀ᶠ z : ℝ × ℝ in 𝓝 0, w 1 (g₀ z) = γ z) :
    ∃ (E : V.carrier ≃ₜ V.carrier)
      (hE : E '' (𝓡∂ (2 + 1)).boundary V.carrier = (𝓡∂ (2 + 1)).boundary V.carrier)
      (q' : ℝ → S'.surface.carrier → S'.surface.carrier),
      IsSmoothingTrack S' q' ∧ (T.map E hE).IsRegular ∧
        (d.map E hE).MarksMatch ∧ (∀ y, E (V.inEnd y) = V.inEnd (w 1 y)) ∧
        ∀ y, E (V.outEnd y) = V.outEnd (q' 1 y) := by
  obtain ⟨e, hB, q, q', hq, hq', hin, hout, hor, hleg, hsm⟩ :=
    exists_smoothing_tracks hT hfree hd.bottom hd.top
  set Q := Equiv.ofBijective (q 1) (hq.bijective 1) with hQ
  set v : ℝ → S.surface.carrier → S.surface.carrier :=
    fun t => w t ∘ (Equiv.ofBijective (q t) (hq.bijective t)).symm with hvdef
  have hv : IsSmoothingTrack S v := hw.comp hq.symm
  obtain ⟨χ, hχ, hχin, hχout, hχor⟩ := exists_inEnd_shear V hv.continuous hv.bijective hv.eq_id
  have hB' : e.trans χ '' (𝓡∂ (2 + 1)).boundary V.carrier =
      (𝓡∂ (2 + 1)).boundary V.carrier :=
    (image_comp χ e _).trans ((congrArg (image χ) hB).trans hχ)
  have hvq : ∀ y, v 1 (q 1 y) = w 1 y := fun y => congrArg (w 1) (Q.symm_apply_apply y)
  have hinj : Injective V.inEnd := fun x y h => congrArg Prod.snd (V.injective_inCollar h)
  have hne : ∀ x y, V.inEnd x ≠ V.outEnd y := fun x y h =>
    disjoint_left.1 V.disjoint_range ⟨_, rfl⟩ ⟨_, h.symm⟩
  have hzero : ∀ a, (T.map e hB).chart a.1 (inward a.2 0 0 0) = e (T.legPoint a 1) := fun a => by
    rw [chart_map, legPoint_one]
  have key : ∀ a, T.mate a = none →
      ((∃ g : ℝ × ℝ → S.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
          ∀ᶠ z : ℝ × ℝ in 𝓝 0,
            (T.map (e.trans χ) hB').chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (g z)) ∨
        ∃ g : ℝ × ℝ → S'.surface.carrier, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ g 0 ∧
          ∀ᶠ z : ℝ × ℝ in 𝓝 0,
            (T.map (e.trans χ) hB').chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g z)) ∧
      (T.map (e.trans χ) hB').legFrame a 1 = T.legFrame a 1 := by
    intro a ha
    rw [← hleg a ha]
    rcases hsm a ha with ⟨g, hg, hgz⟩ | ⟨g, hg, hgz⟩
    · have h₀ : ∀ᶠ z : ℝ × ℝ in 𝓝 0,
          T.chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (Q.symm (g z)) := by
        filter_upwards [hgz] with z hz
        refine e.injective ?_
        rw [hin, ← T.chart_map e hB, hz]
        exact congrArg V.inEnd (Q.apply_symm_apply _).symm
      obtain ⟨γ, hγ, hγz⟩ := hseam a ha _ h₀
      have hev : ∀ᶠ z : ℝ × ℝ in 𝓝 0,
          (T.map (e.trans χ) hB').chart a.1 (inward a.2 z.1 z.2 0) = V.inEnd (v 1 (g z)) := by
        filter_upwards [hgz] with z hz
        rw [chart_map] at hz ⊢
        show χ (e _) = _
        rw [hz, hχin]
      refine ⟨Or.inl ⟨γ, hγ, ?_⟩, ?_⟩
      · filter_upwards [hev, hγz] with z hz hz'
        exact hz.trans (congrArg V.inEnd hz')
      obtain ⟨p, hp, hpt⟩ : ∃ p ∈ S.marks, g 0 = p.pt := by
        have h1 : e (T.legPoint a 1) = V.inEnd (g 0) :=
          (hzero a).symm.trans hgz.self_of_nhds
        rcases hd.free a ha with ⟨p, hp, -, -, hl⟩ | ⟨p, hp, -, -, hl⟩
        · refine ⟨p, hp, hinj (h1.symm.trans ?_)⟩
          rw [show T.legPoint a 1 = V.inEnd p.pt from congrArg Bundle.TotalSpace.proj hl, hin,
            hq.apply_pt p hp]
        · rw [show T.legPoint a 1 = V.outEnd p.pt from congrArg Bundle.TotalSpace.proj hl,
            hout] at h1
          exact absurd h1.symm (hne _ _)
      exact legFrame_one_eq_of_germ (S := S) hgz hev (hg.mdifferentiableAt (by simp))
        (hpt ▸ hv.mdifferentiableAt hp 1) (by rw [hpt, hv.apply_pt p hp])
        (by rw [hpt]; exact hv.mfderiv_eq p hp 1)
    · have hev : ∀ᶠ z : ℝ × ℝ in 𝓝 0,
          (T.map (e.trans χ) hB').chart a.1 (inward a.2 z.1 z.2 0) = V.outEnd (g z) := by
        filter_upwards [hgz] with z hz
        rw [chart_map] at hz ⊢
        show χ (e _) = _
        rw [hz, hχout]
      exact ⟨Or.inr ⟨g, hg, hev⟩, (legFrame_one hev).trans (legFrame_one hgz).symm⟩
  obtain ⟨E, hE, hR, hM, hi, ho⟩ := exists_regular_marksMatch (d := d) (e := e.trans χ) (hB := hB')
    (q := w) (q' := q') (fun y => (congrArg χ (hin y)).trans
      ((hχin _).trans (congrArg V.inEnd (hvq y))))
    (fun y => (congrArg χ (hout y)).trans (hχout _)) (isOriented_map_trans hB' (hχor _ (hor _ hT))) (fun a ha => (key a ha).1)
    (hd.map_of_legFrame_eq _ hB' fun a ha => (key a ha).2)
  exact ⟨E, hE, q', hq', hR, hM, hi, ho⟩

end DefectTQFT.TetraSystem.DualData

end
