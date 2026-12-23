/-
Self-bijections of an edge block fixed on the shadow.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeCones
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeRims

/-!
# Twists of edge blocks

A bijection of the part around an edge fixed on the shadow and a bijection of the prism over the
upper link that joins the identity to it, fixes the lines of the triangles and keeps the prisms
over their cells, make a bijection of the block, the identity at one end and the given one at the
other, fixed on the shadow and keeping the cells shared with the triangles; on the side of the
prism it is the given bijection, read on the rim.

## Main results

* `HandleCalculus.exists_edgeTwist`: the bijection.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet fullSet restrict centre_mem_iff fullSet_derived)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c}
  {X : Set E} {v w : E}

omit [FiniteDimensional ℝ E] in
/-- The centre of a face lies in the part around it. -/
theorem centre_mem_upChains {σ : Finset E} (hσ : σ ∈ K.faces)
    (hc₁ : IsCentreMap (derived K c hc) c₁) :
    c σ ∈ chainSet (derived K c hc) c₁ (upChains K c σ) := by
  have hp : ({c σ} : Finset E) ∈ (derived K c hc).faces := singleton_mem_derived.2 ⟨σ, hσ, rfl⟩
  exact mem_iUnion₂.2 ⟨{{c σ}}, ⟨⟨by simp [hp], by simp⟩,
    by simpa using singleton_mem_upChains hc hσ⟩, by simp [hc₁.apply_singleton hp]⟩

/-- **Twists.** -/
theorem exists_edgeTwist (hK : K.faces.Finite) (hfull : fullSet K X = X)
    (hX : IsClosedPLSimplePolyhedron X) (hc₁ : IsCentreMap (derived K c hc) c₁) (hvw : v ≠ w)
    (he : ({v, w} : Finset E) ∈ K.faces) (heX : (({v, w} : Finset E) : Set E) ⊆ X)
    {q : E → Fin 3 → ℝ}
    (hq : IsPiecewiseAffineBijOn q (upperLink K c hc {v, w}).space (Metric.sphere 0 1))
    {j : ℝ →ᴬ[ℝ] E} {Γ : E × ℝ → E}
    (hΓ : IsPiecewiseAffineBijOn Γ
      (chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ Icc (0 : ℝ) 1)
      (dualCell (derived K c hc) c₁ {c {v, w}}))
    (hval : ∀ u ∈ chainSet (derived K c hc) c₁ (upChains K c {v, w}), ∀ t ∈ Icc (0 : ℝ) 1,
      splitMap {v, w} hc₁ (Γ (u, t)) = (j t, u))
    (hbase : Γ '' (chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ {0} ∪
          chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ {1} ∪
          chainSet (derived K c hc) c₁ (upChains K c {v, w} \ {{c {v, w}}}) ×ˢ Icc (0 : ℝ) 1) =
        (upperLink (derived K c hc) c₁ hc₁ {c {v, w}}).space)
    (hcells : ∀ τ ∈ K.faces, {v, w} ⊆ τ →
      Γ '' (chainSet (derived K c hc) c₁ {b ∈ upChains K c {v, w} | c τ ∈ b} ×ˢ Icc (0 : ℝ) 1) =
        dualCell (derived K c hc) c₁ {c {v, w}, c τ})
    {χ : E → E} (hχ : IsPiecewiseAffineBijOn χ
      (chainSet (derived K c hc) c₁ (upChains K c {v, w}))
      (chainSet (derived K c hc) c₁ (upChains K c {v, w})))
    (hχX : ∀ u ∈ chainSet (derived K c hc) c₁ (upChains K c {v, w}), u ∈ X → χ u = u)
    {ψ : E → E} {H : E × ℝ → E × ℝ}
    (hH : IsPiecewiseAffineBijOn H ((upperLink K c hc {v, w}).space ×ˢ Icc (0 : ℝ) 1)
      ((upperLink K c hc {v, w}).space ×ˢ Icc (0 : ℝ) 1))
    (hH01 : ∀ x ∈ (upperLink K c hc {v, w}).space, H (x, 0) = (x, 0) ∧ H (x, 1) = (ψ x, 1))
    (hψ : ∀ y ∈ chainSet (derived K c hc) c₁ (upChains K c {v, w} \ {{c {v, w}}}),
      ψ (eraseMap {v, w} hc₁ y) = eraseMap {v, w} hc₁ (χ y))
    (hHP : ∀ τ ∈ K.faces, {v, w} ⊂ τ → (τ : Set E) ⊆ X → ∀ t ∈ Icc (0 : ℝ) 1,
      H (c τ, t) = (c τ, t))
    (hHD : ∀ τ ∈ K.faces, {v, w} ⊂ τ → (τ : Set E) ⊆ X →
      H '' (dualCell (upperLink K c hc {v, w}) c₁ {c τ} ×ˢ Icc (0 : ℝ) 1) =
        dualCell (upperLink K c hc {v, w}) c₁ {c τ} ×ˢ Icc (0 : ℝ) 1) :
    ∃ g : E → E, IsPiecewiseAffineBijOn g (dualCell (derived K c hc) c₁ {c {v, w}})
        (dualCell (derived K c hc) c₁ {c {v, w}}) ∧
      EqOn g id (X ∩ dualCell (derived K c hc) c₁ {c {v, w}}) ∧
      (∀ u ∈ chainSet (derived K c hc) c₁ (upChains K c {v, w}), g (Γ (u, 0)) = Γ (u, 0)) ∧
      (∀ u ∈ chainSet (derived K c hc) c₁ (upChains K c {v, w}), g (Γ (u, 1)) = Γ (χ u, 1)) ∧
      (∀ τ ∈ K.faces, {v, w} ⊂ τ → (τ : Set E) ⊆ X →
        g '' dualCell (derived K c hc) c₁ {c {v, w}, c τ} =
          dualCell (derived K c hc) c₁ {c {v, w}, c τ}) ∧
      ∀ u ∈ chainSet (derived K c hc) c₁ (upChains K c {v, w} \ {{c {v, w}}}),
        ∀ t ∈ Icc (0 : ℝ) 1,
          ∃ z ∈ chainSet (derived K c hc) c₁ (upChains K c {v, w} \ {{c {v, w}}}) ×ˢ Icc (0 : ℝ) 1,
            g (Γ (u, t)) = Γ z ∧
              Prod.map (eraseMap {v, w} hc₁) id z = H (eraseMap {v, w} hc₁ u, t) := by
  classical
  set e : Finset E := {v, w} with hedef
  set U := chainSet (derived K c hc) c₁ (upChains K c e)
  set R := chainSet (derived K c hc) c₁ (upChains K c e \ {{c e}}) with hRdef
  have hp : ({c e} : Finset E) ∈ (derived K c hc).faces := singleton_mem_derived.2 ⟨e, he, rfl⟩
  have hE := isPiecewiseAffineBijOn_eraseMap_upRim he hK hc₁
  obtain ⟨PR, hPR, hPRs⟩ :=
    exists_complex_chainSet (finite_derived hK) hc₁ (upChains K c e \ {{c e}})
  obtain ⟨i, hi, hiinv⟩ := exists_symm_space hPR (hPRs.symm ▸ hE)
  rw [hPRs] at hi hiinv
  have hχR : χ '' R = R := image_upRim hK he hc₁ hq hK he hc₁ hq hχ
  obtain ⟨hM, hM0, hM1⟩ := exists_rimFamily hE hi hiinv hH hH01
    (fun y hy ↦ hχR.subset (mem_image_of_mem χ hy)) hψ
  set M := Prod.map i id ∘ H ∘ Prod.map (eraseMap e hc₁) id
  obtain ⟨g, hg, hg0, hg1, hgM, hrad⟩ := exists_prismCone (hc := hc₁) (finite_derived hK) hp
    (U := U) (R := R) (exists_complex_chainSet (finite_derived hK) hc₁ _)
    (exists_complex_chainSet (finite_derived hK) hc₁ _) (chainSet_mono sdiff_subset) hΓ
    ⟨c e, centre_mem_upChains he hc₁⟩ hbase hχ hχR hM hM0 hM1
  -- the lines of the triangles
  have hline : ∀ u ∈ R, u ∈ X → ∀ t ∈ Icc (0 : ℝ) 1, M (u, t) = (u, t) := fun u hu huX t ht ↦ by
    obtain ⟨τ, hτ, heτ, hτX, rfl⟩ := exists_centre_of_mem_upRim hfull hX hc₁ hvw he hu huX
    obtain ⟨-, -, hy⟩ := centre_pair_mem_upRim hc₁ he hτ heτ
    simp only [M, Function.comp_apply, Prod.map_apply, id_eq]
    rw [show eraseMap e hc₁ (c₁ {c e, c τ}) = c τ from hy, hHP τ hτ heτ hτX t ht, Prod.mk.injEq]
    exact ⟨(congrArg i hy.symm).trans (hiinv.1 hu), rfl⟩
  have hfix : ∀ y ∈ (upperLink (derived K c hc) c₁ hc₁ {c e}).space, y ∈ X → g y = y := by
    intro y hy hyX
    obtain ⟨⟨u, t⟩, hut, rfl⟩ := hbase.superset hy
    have hmem : (u, t) ∈ U ×ˢ Icc (0 : ℝ) 1 := by
      rcases hut with (h | h) | h
      · exact ⟨h.1, by rw [mem_singleton_iff.1 h.2]; simp⟩
      · exact ⟨h.1, by rw [mem_singleton_iff.1 h.2]; simp⟩
      · exact ⟨chainSet_mono sdiff_subset h.1, h.2⟩
    have huX : u ∈ X := by
      have h := (isPiecewiseAffineBijOn_splitMap_fullSet he hK hc₁ heX).bijOn.mapsTo
        ⟨hfull.symm ▸ hyX, space_upperLink_subset hy⟩
      rw [hval u hmem.1 t hmem.2] at h
      rw [← hfull, fullSet_eq_chainSet_derived hc hc₁]
      exact chainSet_mono (fun b hb ↦ hb.2) h.2
    rcases hut with (h | h) | h
    · rw [show t = 0 from h.2, hg0 u h.1]
    · rw [show t = 1 from h.2, hg1 u h.1, hχX u h.1 huX]
    · rw [hgM (u, t) h, hline u h.1 huX t h.2]
  refine ⟨g, hg, fun x hx ↦ ?_, hg0, hg1, fun τ hτ heτ hτX ↦ ?_, fun u hu t ht ↦
    ⟨M (u, t), hM.bijOn.mapsTo ⟨hu, ht⟩, hgM (u, t) ⟨hu, ht⟩, Prod.ext
      (hiinv.2 (hH.bijOn.mapsTo (mk_mem_prod (hE.bijOn.mapsTo hu) ht)).1) rfl⟩⟩
  · have hx' : x ∈ chainSet (derived K c hc) c₁
        ({r | ({c e} : Finset E) ⊆ r} ∩ {r | (r : Set E) ⊆ X}) := by
      rw [← chainSet_inter hc₁]
      refine ⟨dualCell_eq_chainSet.subset hx.2, ?_⟩
      rw [chainSet_eq_biUnion (S := {r | (r : Set E) ⊆ X}) hc₁
        fun r hr q hq _ ↦ (Finset.coe_subset.2 hq).trans hr]
      exact (fullSet_derived hc hfull).superset hx.1
    have hne : (chainSet (derived K c hc) c₁
        (({r | ({c e} : Finset E) ⊆ r} ∩ {r | (r : Set E) ⊆ X}) \ {{c e}})).Nonempty := by
      refine ⟨c₁ {c e, v}, mem_iUnion₂.2 ⟨{{c e, v}},
        ⟨⟨by simp [hedef ▸ pair_centre_mem_derived (hc := hc) he], by simp⟩, ?_⟩, by simp⟩⟩
      rw [Finset.coe_singleton, singleton_subset_iff]
      refine ⟨⟨(by simp : ({c e} : Finset E) ⊆ {c e, v}), ?_⟩, fun h ↦ ?_⟩
      · show ((({c e, v} : Finset E)) : Set E) ⊆ X
        rw [Finset.coe_insert, Finset.coe_singleton, insert_subset_iff, singleton_subset_iff]
        exact ⟨(centre_mem_iff hc hfull he).2 heX, heX (by simp [hedef])⟩
      · exact (centre_ne_of_pair hvw he hc).1 (Finset.mem_singleton.1
          (mem_singleton_iff.1 h ▸ show v ∈ ({c e, v} : Finset E) by simp)).symm
    have hSe : ({c e} : Finset E) ∈
        ({r | ({c e} : Finset E) ⊆ r} ∩ {r | (r : Set E) ⊆ X} : Set (Finset E)) :=
      ⟨subset_rfl (a := ({c e} : Finset E)), by simpa using (centre_mem_iff hc hfull he).2 heX⟩
    rw [chainSet_eq_coneOver hp hSe (fun r hr ↦ hr.1) hne, hc₁.apply_singleton hp] at hx'
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hx'
    have hyb : y ∈ (upperLink (derived K c hc) c₁ hc₁ {c e}).space := by
      rw [space_upperLink hc₁]
      exact chainSet_mono (fun r (hr : r ∈ ({r | ({c e} : Finset E) ⊆ r} ∩
        {r | (r : Set E) ⊆ X}) \ {{c e}}) ↦ hr.1.1.ssubset_of_ne (Ne.symm hr.2)) hy
    have hyX : y ∈ X := by
      rw [← fullSet_derived hc hfull]
      have h := chainSet_mono (S' := {r : Finset E | (r : Set E) ⊆ X})
        (fun r hr ↦ hr.1.2) hy
      rwa [chainSet_eq_biUnion (S := {r | (r : Set E) ⊆ X}) hc₁
        fun r hr q hq _ ↦ (Finset.coe_subset.2 hq).trans hr] at h
    show g (c e + t • (y - c e)) = c e + t • (y - c e)
    rw [hrad y hyb t ht, hfix y hyb hyX]
  · -- the cells of the triangles
    set D := dualCell (upperLink K c hc e) c₁ {c τ}
    set St := chainSet (derived K c hc) c₁ {b ∈ upChains K c e | c τ ∈ b}
    have hSt : St ⊆ R := chainSet_mono fun b hb ↦ ⟨hb.1, fun h ↦ heτ.ne' (hc.injOn hτ he
      (Finset.mem_singleton.1 (mem_singleton_iff.1 h ▸ hb.2)))⟩
    have hESt : eraseMap e hc₁ '' St = D := image_eraseMap_upStar hK he hc₁ hτ heτ
    have hiD : i '' D = St := by rw [← hESt]; exact (hiinv.1.mono hSt).image_image
    have hMD : M '' (St ×ˢ Icc (0 : ℝ) 1) = St ×ˢ Icc (0 : ℝ) 1 := by
      rw [image_comp, image_comp, prodMap_image_prod, hESt, image_id, hHD τ hτ heτ hτX,
        prodMap_image_prod, hiD, image_id]
    rw [← hcells τ hτ heτ.subset, ← image_comp]
    conv_rhs => rw [← hMD, ← image_comp]
    exact image_congr fun z hz ↦ hgM z ⟨hSt hz.1, hz.2⟩

end HandleCalculus
