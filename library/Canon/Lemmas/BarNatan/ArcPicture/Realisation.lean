/-
Every record of a planar arc diagram has a picture.
-/
import Canon.Lemmas.BarNatan.ArcPicture.Completion
import Canon.Lemmas.BarNatan.ArcPicture.Draw
import Canon.Lemmas.BarNatan.ArcPicture.Recognition
import Canon.Lemmas.BarNatan.ArcPicture.Record
import Canon.Lemmas.BarNatan.ArcPicture.StrungPicture

/-!
# Every record of a planar arc diagram has a picture

The places of a record are joined by strings, together with further places, until the places with
one region lie on one face.  Then the regions of the record are regions of the picture.

## Main results

* `BarNatan.HoledDisc.IsStrung.exists_regions`: the regions of a system of strings by their labels.
* `BarNatan.ArcPicture.exists_picture`: the picture of a record.
-/

open Set Metric Filter Topology Jordan Equiv
open scoped Real

noncomputable section

namespace BarNatan

/-- The regions next to the marked points, by their labels. -/
theorem HoledDisc.IsStrung.exists_regions {ι : Type} [Finite ι] [DecidableEq ι] {H : HoledDisc ι}
    {D R : Type*} [Fintype D] [DecidableEq D] {v : D → Option ι} {φ : D → ℝ} {σ β : Perm D}
    {A : D → Set ℂ} {ρ : D → R} (h : H.IsStrung v φ β A) (hσ : H.IsTurn v φ σ)
    (hL : IsLabelling v σ β ρ)
    (hconn : ∀ u : D → ZMod 2, (∀ d, u (σ d) = u d) → (∀ d, u (β d) = u d) → ∀ d e, u d = u e)
    (hρ : Function.Surjective ρ) {X : Set ℂ} (hX : H.surface \ ⋃ d, A d ⊆ X) :
    ∃ T : R → Set ℂ, (∀ r, ∃ z ∈ X, T r = connectedComponentIn X z) ∧
      (∀ d, ∀ᶠ t in 𝓝[>] 0, H.along (v d) (φ d - t) ∈ T (ρ d)) ∧
      ∀ d, β d = d → H.along (v d) (φ d) ∈ T (ρ d) := by
  have key : ∀ d, ∃ z ∈ X, (∀ᶠ t in 𝓝[>] 0, H.along (v d) (φ d - t) ∈ connectedComponentIn X z) ∧
      (β d = d → H.along (v d) (φ d) ∈ connectedComponentIn X z) := fun d => by
    obtain ⟨S, hS, hSX, h₁, -⟩ := h.exists_of_sameCycle hσ (Perm.SameCycle.refl (σ * β) d)
    obtain ⟨t, ht⟩ := h₁.exists
    refine ⟨_, hX (hSX ht), h₁.mono fun _ h₂ => hS.subset_connectedComponentIn ht (hSX.trans hX) h₂,
      fun hd => ?_⟩
    obtain ⟨S', hS', hSX', hSS', h₂⟩ := h.exists_mem hσ hd hS hSX h₁
    exact hS'.subset_connectedComponentIn (hSS' ht) (hSX'.trans hX) h₂
  choose z hz hz₁ hz₂ using key
  have hzz : ∀ d, connectedComponentIn X (z (Function.surjInv hρ (ρ d))) =
      connectedComponentIn X (z d) := fun d => by
    obtain ⟨S, hS, hSX, h₁, h₂⟩ := h.exists_of_sameCycle hσ
      (hL.sameCycle hσ.vertex hconn (Function.surjInv_eq hρ (ρ d)))
    obtain ⟨t, ht, ht'⟩ := (h₁.and (hz₁ _)).exists
    obtain ⟨t', hs, hs'⟩ := (h₂.and (hz₁ _)).exists
    rw [connectedComponentIn_eq ht', connectedComponentIn_eq hs', connectedComponentIn_eq
      (hS.subset_connectedComponentIn ht (hSX.trans hX) hs)]
  exact ⟨fun r => connectedComponentIn X (z (Function.surjInv hρ r)), fun r => ⟨_, hz _, rfl⟩,
    fun d => by simpa only [hzz] using hz₁ d, fun d => by simpa only [hzz] using hz₂ d⟩

open HoledDisc

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ}

/-- **Every record is drawn**: it is a record of some picture. -/
theorem ArcPicture.exists_picture (c : PlanarArcCode ι ks k) :
    ∃ P : ArcPicture ι ks k, P.IsRecord c := by
  classical
  obtain ⟨α, ρ, hL, hconn, hx, hb, hl⟩ := c.exists_isLabelling
  have hρ : Function.Surjective ρ := fun r => by
    have h₁ := c.connected (fun r => decide (r ∈ range ρ))
      (fun x => by simp only [← (hx _).2, mem_range_self]) (fun l => by
        rw [← (hl l).2, Sym2.map_mk, Sym2.mk_isDiag_iff]
        simp only [mem_range_self]) r (c.base none)
    have h₂ : c.base none ∈ range ρ := ⟨_, (hb none).2⟩
    simpa [h₂] using h₁
  -- the strings
  obtain ⟨β, hLβ, hconnβ, hβ⟩ := hL.exists_completion hconn (by
    rintro u hu ⟨d, j⟩ ⟨d', j'⟩ (rfl : d = d')
    exact CombinatorialMapB.eq_of_sameCycle (θ := finRotate _) (o := fun j => u ⟨d, j⟩)
      (fun j => hu ⟨d, j⟩) (sameCycle_finRotate _ j j')) (Fintype.equivFin _)
    (τ := nextPlace c.numPlaces _) rfl
  obtain ⟨H⟩ : Nonempty (HoledDisc (ι ⊕ Fin c.toArcDiagram.loops)) := inferInstance
  have hσ := H.isTurn_nextPlace c.numPlaces (Fintype.card (Σ d, Fin (c.numPlaces d + 1)))
  obtain ⟨A, hA⟩ := hσ.exists_isStrung hLβ.flip fun z hz =>
    let ⟨f, hf⟩ := hLβ.potential z hz
    ⟨fun d => f (ρ d.2), fun d => congrArg f (hLβ.face d), hf⟩
  generalize Fintype.card (Σ d, Fin (c.numPlaces d + 1)) = M at *
  -- the picture
  have hl' : ∀ l, β (Fin.last M, ⟨some (Sum.inr l), 0⟩) = (Fin.last M, ⟨some (Sum.inr l), 1⟩) :=
    fun l => by rw [hβ, (hl l).1]
  have hsA := fun l => hA.isArc_hole (hl' l)
  obtain ⟨P, hPH, hPθ, hPA, hpair, hclosed⟩ :=
    hA.exists_arcPicture (fun x => by rw [hβ, (hx x).1]) hl'
  -- the regions
  obtain ⟨T, hT, hT₁, hT₂⟩ := hA.exists_regions hσ hLβ hconnβ (fun r => by
    obtain ⟨d, hd⟩ := hρ r
    exact ⟨(Fin.last M, d), hd⟩) (X := P.surface \ ⋃₀ P.arcs) (fun z hz => by
      rw [hPH, hPA]
      refine ⟨H.surface_subset_fill hz.1, ?_⟩
      rintro ⟨_, ⟨x, rfl⟩ | ⟨l, rfl⟩, h₁⟩
      · exact hz.2 (mem_iUnion.2 ⟨_, h₁⟩)
      · refine hz.2 (mem_iUnion.2 ⟨_, h₁.elim id fun h₂ => ?_⟩)
        rcases H.eq_or_of_mem_diameter h₂ hz.1 with rfl | rfl
        exacts [(hsA l).1.left_mem, (hsA l).1.right_mem])
  have hside : ∀ {f : ℝ → ℝ} {s : Set ℝ} {x}, Continuous f → f (endAngle x) = 0 →
      (∀ θ ∈ s, 0 < f θ) → (∀ θ, endAngle x - sense (ArcDiagram.circle x) * f θ = θ) →
        ∀ᶠ θ in 𝓝[s] endAngle x, H.fill.point (ArcDiagram.circle x) θ ∈ T (c.region x) :=
    fun {f s x} hf hfx hfs hfθ => by
      have h₁ : Tendsto f (𝓝[s] endAngle x) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
        ⟨tendsto_nhdsWithin_of_tendsto_nhds (hfx ▸ hf.tendsto _),
          eventually_mem_nhdsWithin.mono hfs⟩
      refine (h₁.eventually (hT₁ (Fin.last M, c.placeOf x))).mono fun θ h₂ => ?_
      have h₃ := H.along_placeOf M x (f θ)
      rw [hfθ] at h₃
      rw [← h₃, ← (hx x).2]
      exact h₂
  obtain ⟨c', L', R', h'⟩ := P.exists_isRecord
  refine ⟨P, _, T, h'.of_mem_regions (fun x => ⟨_, hPA ▸ Or.inl ⟨x, rfl⟩, hpair x⟩) hclosed hT
    (fun q => ?_) (fun y => ?_) (fun i => ?_) fun l => ?_⟩
  · rw [hPθ, hPH]
    exact hside (f := fun θ => θ - endAngle (Sum.inl q)) (continuous_sub_right _) (sub_self _)
      (fun θ h => sub_pos.2 h) fun θ => by simp [ArcDiagram.circle, sense]
  · rw [hPθ, hPH]
    exact hside (f := fun θ => endAngle (Sum.inr y) - θ) (continuous_sub_left _) (sub_self _)
      (fun θ h => sub_pos.2 h) fun θ => by simp [ArcDiagram.circle, sense]
  · have h₁ := hT₂ (Fin.last M, ⟨i.map Sum.inl, 0⟩) (by rw [hβ, (hb i).1])
    dsimp only at h₁
    rw [place_last, (hb i).2] at h₁
    rw [hPH, fill_point]
    simpa [along] using h₁
  · have h₁ : ∀ j : Fin 2, ∀ᶠ t in 𝓝[>] (0 : ℝ), H.point (some (Sum.inr l)) ((j : ℕ) * π - t) ∈
        T (ρ ⟨some (Sum.inr l), j⟩) := fun j =>
      (hT₁ (Fin.last M, ⟨some (Sum.inr l), j⟩)).mono fun t ht => H.along_hole M l j t ▸ ht
    have hcl : ∀ j : Fin 2, H.point (some (Sum.inr l)) ((j : ℕ) * π) ∈
        closure (T (ρ ⟨some (Sum.inr l), j⟩)) := fun j => by
      have h₂ := ((H.continuous_point (some (Sum.inr l))).comp
        (continuous_sub_left ((j : ℕ) * π))).tendsto 0
      rw [Function.comp_apply, sub_zero] at h₂
      exact mem_closure_of_tendsto (h₂.mono_left nhdsWithin_le_nhds) (h₁ j)
    have h0 : (((0 : Fin 2) : ℕ) : ℝ) * π = 0 := by simp
    have h1 : (((1 : Fin 2) : ℕ) : ℝ) * π = π := by simp
    refine ⟨_, _, (hl l).2.symm, fun e => ?_, ⟨_, Or.inl (hsA l).1.left_mem, h0 ▸ hcl 0⟩,
      ⟨_, Or.inl (hsA l).1.right_mem, h1 ▸ hcl 1⟩⟩
    obtain ⟨t, ⟨ht₀, ht₁⟩, ht⟩ := (((h₁ 0).and (h₁ 1)).and (Ioo_mem_nhdsGT Real.pi_pos)).exists
    have ht' := Real.sin_pos_of_mem_Ioo ht
    rw [h0] at ht₀
    rw [h1] at ht₁
    refine not_isPreconnected_of_sin (hsA l).1 (hsA l).2 (disjoint_of_mem_regions (hT _)
      (hclosed.mapsTo (mem_univ l)).1) ht₁ (e.subset ht₀) ?_ ?_
      (isPreconnected_of_mem_regions (hT _))
    · rwa [Real.sin_pi_sub]
    · rwa [zero_sub, Real.sin_neg, neg_neg_iff_pos]

end BarNatan
