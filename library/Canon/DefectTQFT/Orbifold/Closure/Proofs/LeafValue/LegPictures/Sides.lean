/-
The shown stretches of the separated legs.
-/
import Canon.DefectTQFT.Orbifold.Closure.Proofs.LeafValue.LegPictures.Shown

/-!
# The shown stretches of the legs

A figure that reads the layers shows a separated leg before its face, in every parameter, with the
framing of the leg, and near the face with the framing of the sewn chart, as far as these framings
are to the viewer.

## Main results

* `FurtherProofs.Orbifold.LayerSeparation.legHeight_lt_one`: before its face a leg is below the
  upper end.
* `FurtherProofs.Orbifold.LayerSeparation.ReadsLayers.leg_shown`: the leg before the face.
* `FurtherProofs.Orbifold.LayerSeparation.ReadsLayers.face_shown`: the leg near the face.
-/

open Set Filter Function Topology DefectTQFT RibbonGraphB FieldTheoryResults.Orbifold
open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

universe v u

noncomputable section

namespace FurtherProofs.Orbifold

variable {g N : ℕ} {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
  {hδ : IsRegionPattern g δ} {hK : IsRegionChart (reference_le g) δ (referenceChart g N)}
  {μ : ℝ} {cl : ℝ → ℝ} {A : RegionCollar hδ hK} {Ks ε η r₀ d w₁ w₂ σ : ℝ}
  {P : LayerPosition A N Ks ε η r₀}

namespace LayerSeparation

/-- **Before its face a separated leg is below the upper end.** -/
theorem legHeight_lt_one (S : LayerSeparation P d w₁ w₂ σ)
    (a : Fin (doubleCollar hδ hK).card × Fin 4) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    S.legHeight a t < 1 := by
  set e := BordismB.cylinderDiffeomorph (atomSurface g).surface
  refine ((e (S.move (P.legPlace a t))).1.2.2).lt_of_ne fun h1 => ?_
  have hb : S.move (P.legPlace a t) ∈
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier := by
    have hlev : S.move (P.legPlace a t) =
        cylinderLevel (atomSurface g).surface (e (S.move (P.legPlace a t))) :=
      e.injective (SurfacePattern.cylinderDiffeomorph_level (S := (atomSurface g).surface) _).symm
    rw [hlev]
    exact (cylinderLevel_mem_boundary_iff _ _).2 (.inr h1)
  have hin : P.legPlace a t ∈
      (𝓡∂ (2 + 1)).boundary (BordismB.cylinder (atomSurface g).surface).carrier := by
    have hfix : S.move (P.legPlace a t) = P.legPlace a t :=
      S.move.injective (S.move_boundary _ hb)
    exact hfix ▸ hb
  rw [P.legPlace_of_le a ht.2.le] at hin
  obtain ⟨y, hy, he⟩ := (Set.ext_iff.1 P.map_boundary _).2 hin
  rw [P.map.injective he] at hy
  obtain ⟨j, -, hj⟩ := (doubleCollar hδ hK).chart_mem_boundary
    (TetraSystem.leg_mem_piece a.2 (Ico_subset_Icc_self ht)) hy
  exact ht.2.ne (DualModel.leg_injective ht.1 zero_le_one hj).2

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S : LayerSeparation P d w₁ w₂ σ} {R : ℝ → ℝ × ℝ → ℝ × ℝ} {hc : IsBandLevel g μ cl}
  {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {F : Figure C} {T : C} {fin : ℝ}

/-- **A leg before its face is shown** in a parameter that rises, with its own framing. -/
theorem ReadsLayers.leg_shown (h : S.ReadsLayers (R 1) hc Φ F T fin)
    (hR : IsPlanePath fanDomain R) {a : Fin (doubleCollar hδ hK).card × Fin 4} {φ : ℝ → ℝ} {s : ℝ}
    (hφ : ContDiffAt ℝ ∞ φ s) (hd : 0 < deriv φ s) (ht : φ s ∈ Ico (0 : ℝ) 1)
    (hlo : 1 / 2 ≤ S.legHeight a (φ s))
    (hfin : |(S.legView (R 1) hc a (φ s)).2.2 - 1 / 2| ≤ fin)
    (hτ : (deriv (S.legView (R 1) hc a) (φ s)).2 ≠ 0)
    (hν : IsToViewer (deriv (S.legView (R 1) hc a) (φ s))
      (fderiv ℝ (fun p => frameRead N (R 1) hc
          (S.move (P.map ((doubleCollar hδ hK).chart a.1 p))))
        (DualModel.leg a.2 (φ s)) (DualModel.legFraming a.2 (φ s)))) :
    let γ := S.legView (R 1) hc a ∘ φ
    let e := (doubleCollar hδ hK).outgoing a
    ContDiffAt ℝ ∞ γ s ∧ (deriv γ s).2 ≠ 0 ∧
      ∃ ν, IsToViewer (deriv γ s) ν ∧ (γ s, outward e • deriv γ s, ν, T) ∈ F.1 := by
  intro γ e
  have hhi := S.legHeight_lt_one a ht
  refine showsPath_comp (S.contDiffAt_legView hR hc (.inl ht) hhi) hφ hd.ne' hτ hν ?_
  have ho : outward e * outward e = 1 := by simp only [outward]; split_ifs <;> norm_num
  have hm := h.ribbon_mem ht hlo hhi hfin (e := e) (s := deriv φ s)
    (by show 0 < outward e * deriv φ s * outward e; nlinarith) one_pos 0
  simpa using hm

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- **A leg near its face is shown** with the framing of the sewn chart, which is that of the leg
but for a positive factor and a multiple of the velocity. -/
theorem ReadsLayers.face_shown (h : S.ReadsLayers (R 1) hc Φ F T fin)
    (hR : IsPlanePath fanDomain R) {a b : Fin (doubleCollar hδ hK).card × Fin 4}
    (hab : (doubleCollar hδ hK).mate a = some b) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hlo : 1 / 2 ≤ S.legHeight a t) (hhi : S.legHeight a t < 1)
    (hfin : |(S.legView (R 1) hc a t).2.2 - 1 / 2| ≤ fin)
    (hsew : t < 1 → ∃ k > (0 : ℝ), ∃ m : ℝ, S.sewFraming (R 1) hc a b t =
      k • fderiv ℝ (fun p => frameRead N (R 1) hc
          (S.move (P.map ((doubleCollar hδ hK).chart a.1 p))))
        (DualModel.leg a.2 t) (DualModel.legFraming a.2 t) + m • deriv (S.legView (R 1) hc a) t)
    (hone : t = 1 → S.sewFraming (R 1) hc b a 1 = S.sewFraming (R 1) hc a b 1)
    (hτ : (deriv (S.legView (R 1) hc a) t).2 ≠ 0)
    (hν : IsToViewer (deriv (S.legView (R 1) hc a) t) (S.sewFraming (R 1) hc a b t)) :
    let γ := S.legView (R 1) hc a
    let e := (doubleCollar hδ hK).outgoing a
    ContDiffAt ℝ ∞ γ t ∧ (deriv γ t).2 ≠ 0 ∧
      ∃ ν, IsToViewer (deriv γ t) ν ∧ (γ t, outward e • deriv γ t, ν, T) ∈ F.1 := by
  intro γ e
  refine ⟨S.contDiffAt_legView hR hc (.inr ⟨⟨ht.1, ht.2.trans one_le_two⟩, b, hab⟩) hhi, hτ, _,
    hν, ?_⟩
  have ho : outward e * outward e = 1 := by simp only [outward]; split_ifs <;> norm_num
  rcases ht.2.lt_or_eq with hlt | rfl
  · obtain ⟨k, hk, m, em⟩ := hsew hlt
    have hm := h.ribbon_mem ⟨ht.1, hlt⟩ hlo hhi hfin (e := e) (s := 1)
      (by show 0 < outward e * 1 * outward e; linarith) hk m
    simpa [← em] using hm
  cases he : e with
  | true =>
    have hm := h.crossing_mem hab he hlo hhi hfin (e := true) (s := 1)
      (by simp [outward]) one_pos 0
    simpa using hm
  | false =>
    have hb : (doubleCollar hδ hK).outgoing b = true := by
      have := (doubleCollar hδ hK).outgoing_mate hab
      rw [show (doubleCollar hδ hK).outgoing a = false from he] at this
      simpa using this
    have hpl : S.legView (R 1) hc b = fun r => γ (2 - r) :=
      funext fun r => congrArg (fun z => frameRead N (R 1) hc (S.move z)) (P.legPlace_mate hab r)
    have hval : S.legView (R 1) hc b 1 = γ 1 := by rw [hpl]; norm_num
    have hh : S.legHeight b 1 = S.legHeight a 1 := by
      simp only [legHeight, P.legPlace_mate hab]
      norm_num
    have hder : deriv (S.legView (R 1) hc b) 1 = -deriv γ 1 := by
      rw [hpl, deriv_comp_const_sub]
      norm_num
    have hm := h.crossing_mem ((doubleCollar hδ hK).mate_symm a b hab) hb (hh ▸ hlo) (hh ▸ hhi)
      (by rw [hval]; exact hfin) (e := false) (s := -1)
      (by simp [outward]) one_pos 0
    simpa [hval, hder, hone rfl] using hm

end LayerSeparation

end FurtherProofs.Orbifold

end
