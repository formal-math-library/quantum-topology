/-
Homeomorphic decorated spheres are piecewise linearly homeomorphic.
-/
import Canon.DefectTQFT.Bord.DefectData
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.Proofs.Approximation
import Canon.Lemmas.DefectTQFT.SmoothSphere.Proofs.Orientation

/-!
# Homeomorphic decorated spheres

Two decorated spheres that are homeomorphic with labels and orientations are equivalent, that is
piecewise linearly homeomorphic.

## Main result

* `DefectTQFT.SmoothSphere.equivalent_of_homeomorph`
-/

open Filter Topology SignedModel ComplementaryLemmas.RTDefect DefectTQFT.RTDefect
open DefectTQFT.StratifiedComplex
open scoped OnePoint

universe u

namespace DefectTQFT.SmoothSphere

variable {D : DefectData.{u} 3} {S S' : StratifiedComplex D.Label 1}

/-- **Homeomorphic decorated spheres are equivalent**: a homeomorphism that keeps the labels, and
the orientations on the simplices top in their stratum, may be replaced by a piecewise linear
one. -/
theorem equivalent_of_homeomorph (hS : IsDefectSphere D.adjacency (i := 0) S)
    (hS' : IsDefectSphere D.adjacency (i := 0) S') (f : S.Space ≃ₜ S'.Space)
    (hl : ∀ x, S'.labelAt (f x) = S.labelAt x)
    (ho : ∀ {k s t} (hs : s.card = k + 1) (ht : t.card = k + 1), S.IsTop s → S'.IsTop t →
      ∀ x, S.support x.1 = s → S'.support (f x).1 = t →
        ∃ g, HasLocalDegree (S.orient s * S'.orient t) g (simplexCoords hs x.1) ∧
          ∀ᶠ y in 𝓝 x, S.support y.1 = s → simplexCoords ht (f y).1 = g (simplexCoords hs y.1)) :
    S.Equivalent S' := by
  obtain ⟨c⟩ := nonempty_homeomorph_onePoint hS
  obtain ⟨u, hPL, hv, hsu, hl', hu, -⟩ :=
    exists_piecewiseLinear (frontier_of_isModelledAt D.exists_isDefectSphere S hS.1) c f fun x hx =>
      card_le_two_of_mem_wallFaces (by decide) ⟨(f x).2.2.2.1, fun c => (hl x).trans_ne (hx c)⟩
  refine ⟨⟨u.trans f, hPL, isPLAt_symm hPL, fun x => (hl _).trans (hl' x),
    fun s t k hs ht p hsT htT hps hpt hf h₀ h₀' => ?_⟩⟩
  obtain ⟨⟨σ, l⟩, hσ, hσs⟩ := id hsT
  have h₁ : 0 < s.card := Finset.card_pos.2 (nonempty_of_mem_faces hsT.mem_faces)
  have h₂ := σ.is_le
  obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by
    simp only at hσs
    omega
  · -- points
    have key {P : StratifiedComplex D.Label 1} {s : Finset ℕ} (hs : s.card = 1)
        {p : Fin 1 → P.Space} (hp : ∀ i, P.support (p i).1 ⊆ s) :
        P.support (p 0).1 = s ∧ frameDet s hs (fun i => (p i).1) = 1 := by
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs
      refine ⟨(nonempty_of_mem_faces (p 0).2.2.2.1).subset_singleton_iff.1 (hp 0), ?_⟩
      simp [frameDet, eq_single_of_support_subset_singleton _ (hp 0)]
    obtain ⟨v, hsv⟩ := Finset.card_eq_one.1 hs
    have hup : u (p 0) = p 0 := hv _ v ((key hs hps).1.trans hsv)
    obtain ⟨g, hg, -⟩ := ho (k := 0) hs ht hsT htT (p 0) (key hs hps).1
      (hup ▸ (key ht (p := fun i => f (u (p i))) hpt).1)
    change 0 < sign _ * _ * (sign _ * frameDet t ht fun i => (f (u (p i))).1)
    rw [(key hs hps).2, (key ht (p := fun i => f (u (p i))) hpt).2, mul_one, mul_one,
      ← SignedModel.sign_mul, hg.eq_one, sign_one]
    exact one_pos
  · -- edges
    refine pos_of_isAffineOnHull hs ht hsT.mem_faces htT.mem_faces (fun x hx => ?_) hps hpt hf h₀
      h₀' (ho hs ht hsT htT)
    obtain h | h := eq_or_ne (S.support x.1) s
    · refine hsu x (labelAt_ne (i := σ) (by rw [labelAt, h, hσ]) fun h₃ => ?_)
      simp [hs, h₃] at hσs
    · have h₃ := Finset.card_lt_card (hx.ssubset_of_ne h)
      obtain ⟨v, hxv⟩ := Finset.card_eq_one.1 (show (S.support x.1).card = 1 by
        have := Finset.card_pos.2 (nonempty_of_mem_faces x.2.2.2.1)
        omega)
      rw [hv x v hxv]
  -- triangles
  obtain ⟨ε, hε⟩ := exists_hasChartSign hS c
  obtain ⟨ε', hε'⟩ := exists_hasChartSign hS' (f.symm.trans c)
  have hpos : 0 < ε * ε' := by
    obtain ⟨x, hx, hfx, hcx⟩ : ∃ x : S.Space, (S.support x.1).card = 3 ∧
        (S'.support (f x).1).card = 3 ∧ c x ≠ ∞ := by
      have hd := (dense_setOf_card_support hS).inter_of_isOpen_left
        ((dense_setOf_card_support hS').preimage f.isOpenMap) isOpen_setOf_card_support
      obtain ⟨x, hx, hxd⟩ := hd.inter_open_nonempty (c ⁻¹' {∞}ᶜ)
        (isClosed_singleton.isOpen_compl.preimage c.continuous)
        ⟨c.symm ((0 : ℂ) : OnePoint ℂ), by simp⟩
      exact ⟨x, hxd.1, hxd.2, hx⟩
    obtain ⟨g, hg, hgf⟩ := ho (k := 2) hx hfx (isTop_of_card_eq x.2.2.2.1 hx)
      (isTop_of_card_eq (f x).2.2.2.1 hfx) x rfl rfl
    exact mul_pos_of_hasLocalDegree hε hε' (fun x => by simp) hx hfx rfl rfl hcx hg hgf
  obtain ⟨z, hz, h⟩ := hε.exists_localSign_pos hε' (u.trans f) hs ht hsT.mem_faces htT.mem_faces hps
    hpt hf h₀ h₀'
  have hc (x : S.Space) : f.symm.trans c (u.trans f x) = c (u x) := by simp
  rw [hc] at hz
  simp only [hc, (isotopicThrough_top_iff_localSign c u hz).1 hu, one_mul] at h
  exact pos_of_mul_pos_right h hpos.le

end DefectTQFT.SmoothSphere
