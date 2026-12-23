/-
The ends of the prism of an edge block, and isomorphisms of subcomplexes there.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.BlockTransfer
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeProduct

/-!
# Ends of edge prisms

An isomorphism of full subcomplexes that respects the centres is, on the prisms of the blocks of
corresponding edges, the product with the identity of the segment.  A bijection of the blocks of
corresponding vertices that carries the shared cells onto each other is at that end of the prism
a bijection of the parts around the edges.

## Main results

* `HandleCalculus.edgeProduct_map`: the isomorphism on the prisms.
* `HandleCalculus.exists_endMap`: the bijection at an end.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet IsVertexIso centre_mem_iff)
open Canon.MarkedSphere (isConvexUnion_space)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {c c₁ : Finset E → E}
  {c' c₁' : Finset F → F} {hc : IsCentreMap K c} {hc' : IsCentreMap K' c'} {X : Set E} {X' : Set F}
  {f : E → F} {v w : E}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [DecidableEq E] [DecidableEq F] in
/-- An affine map of the line is given by its values at two points. -/
theorem apply_eq_combination (j : ℝ →ᴬ[ℝ] E) (t : ℝ) : j t = (1 - t) • j 0 + t • j 1 := by
  have h := Convex.combo_affine_apply (f := (j : ℝ →ᵃ[ℝ] E)) (x := (0 : ℝ)) (y := (1 : ℝ))
    (show (1 - t) + t = 1 by ring)
  simp only [ContinuousAffineMap.coe_toAffineMap, smul_eq_mul, mul_zero, mul_one, zero_add] at h
  exact h

/-- **The isomorphism on the prisms.** -/
theorem edgeProduct_map (hK : K.faces.Finite) (hfull : fullSet K X = X)
    (hiso : IsVertexIso f (restrict K X) (restrict K' X')) (hinj : InjOn f X)
    (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
    (he : ({v, w} : Finset E) ∈ K.faces) (heX : (({v, w} : Finset E) : Set E) ⊆ X)
    (haff : ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (({v, w} : Finset E) : Set E)))
    (hK' : K'.faces.Finite) {hc₁ : IsCentreMap (derived K c hc) c₁}
    {hc₁' : IsCentreMap (derived K' c' hc') c₁'}
    (hiso₁ : IsVertexIso f (restrict (derived K c hc) X) (restrict (derived K' c' hc') X'))
    (haff₁ : ∀ r ∈ (restrict (derived K c hc) X).faces,
      ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (r : Set E)))
    (hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r))
    {j : ℝ →ᴬ[ℝ] E} (hj0 : j 0 = c₁ {c {v, w}, v}) (hj1 : j 1 = c₁ {c {v, w}, w})
    (hjm : MapsTo j (Icc (0 : ℝ) 1) (chainSet (derived K c hc) c₁ (lowChains K c {v, w})))
    {Γ : E × ℝ → E}
    (hΓ : IsPiecewiseAffineBijOn Γ
      (chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ Icc (0 : ℝ) 1)
      (dualCell (derived K c hc) c₁ {c {v, w}}))
    (hval : ∀ u ∈ chainSet (derived K c hc) c₁ (upChains K c {v, w}), ∀ t ∈ Icc (0 : ℝ) 1,
      splitMap {v, w} hc₁ (Γ (u, t)) = (j t, u))
    {j' : ℝ →ᴬ[ℝ] F} (hj0' : j' 0 = c₁' {c' {f v, f w}, f v})
    (hj1' : j' 1 = c₁' {c' {f v, f w}, f w}) {Γ' : F × ℝ → F}
    (hΓ' : IsPiecewiseAffineBijOn Γ'
      (chainSet (derived K' c' hc') c₁' (upChains K' c' {f v, f w}) ×ˢ Icc (0 : ℝ) 1)
      (dualCell (derived K' c' hc') c₁' {c' {f v, f w}}))
    (hval' : ∀ u ∈ chainSet (derived K' c' hc') c₁' (upChains K' c' {f v, f w}),
      ∀ t ∈ Icc (0 : ℝ) 1, splitMap {f v, f w} hc₁' (Γ' (u, t)) = (j' t, u))
    {u : E} (hu : u ∈ chainSet (derived K c hc) c₁ (upChains K c {v, w})) (huX : u ∈ X)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Γ (u, t) ∈ X ∧ f u ∈ chainSet (derived K' c' hc') c₁' (upChains K' c' {f v, f w}) ∧
      f (Γ (u, t)) = Γ' (f u, t) := by
  have himg : ({v, w} : Finset E).image f = {f v, f w} := by
    rw [Finset.image_insert, Finset.image_singleton]
  have he' : ({f v, f w} : Finset F) ∈ K'.faces := himg ▸ (hiso.image_mem ⟨he, heX⟩).1
  have hσ := isPiecewiseAffineBijOn_splitMap_dualCell he hK hc₁
  have hu' : u ∈ chainSet (derived K c hc) c₁
      {b ∈ upChains K c {v, w} | ∀ τ ∈ K.faces, c τ ∈ b → ↑τ ⊆ X} := by
    have h : u ∈ chainSet (derived K c hc) c₁ (upChains K c {v, w}) ∩ fullSet K X :=
      ⟨hu, hfull.symm ▸ huX⟩
    rw [fullSet_eq_chainSet_derived hc hc₁, chainSet_inter hc₁] at h
    exact h
  obtain ⟨x, hx, hxe⟩ := (isPiecewiseAffineBijOn_splitMap_fullSet he hK hc₁ heX).bijOn.surjOn
    (mk_mem_prod (hjm ht) hu')
  have hΓu := hΓ.bijOn.mapsTo (mk_mem_prod hu ht)
  obtain rfl : x = Γ (u, t) := hσ.bijOn.injOn hx.2 hΓu (hxe.trans (hval u hu t ht).symm)
  have hxX : Γ (u, t) ∈ X := hfull ▸ hx.1
  obtain ⟨hfx, hsplit⟩ := splitMap_map hfull hiso hinj hcc he heX hc₁ hc₁' hiso₁ haff₁ hcent
    ⟨hxX, hΓu⟩
  rw [hval u hu t ht] at hsplit
  have hσ' := isPiecewiseAffineBijOn_splitMap_dualCell he' hK' hc₁'
  rw [himg] at hfx hsplit
  have hm := hσ'.bijOn.mapsTo hfx
  rw [hsplit] at hm
  refine ⟨hxX, hm.2, hσ'.bijOn.injOn hfx (hΓ'.bijOn.mapsTo (mk_mem_prod hm.2 ht)) ?_⟩
  rw [hsplit, hval' _ hm.2 t ht]
  refine Prod.ext ?_ rfl
  obtain ⟨g, hg⟩ := haff
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, j s ∈ convexHull ℝ (({v, w} : Finset E) : Set E) :=
    fun s hs ↦ ((chainSet_lowChains he hc₁).subset (hjm hs)).1
  have hend : ∀ z, (z = v ∨ z = w) → ({c {v, w}, z} : Finset E) ∈ (derived K c hc).faces →
      f (c₁ {c {v, w}, z}) = c₁' {c' {f v, f w}, f z} := fun z hz hzf ↦ by
    have hzX : (({c {v, w}, z} : Finset E) : Set E) ⊆ X := by
      rw [Finset.coe_insert, Finset.coe_singleton, insert_subset_iff, singleton_subset_iff]
      exact ⟨(centre_mem_iff hc hfull he).2 heX, heX (by rcases hz with rfl | rfl <;> simp)⟩
    rw [← hcent _ ⟨hzf, hzX⟩, Finset.image_insert, Finset.image_singleton,
      ← hcc _ ⟨he, heX⟩, himg]
  have hew : ({c {v, w}, w} : Finset E) ∈ (derived K c hc).faces := by
    have hwv : ({w, v} : Finset E) ∈ K.faces := Finset.pair_comm v w ▸ he
    have := pair_centre_mem_derived (hc := hc) hwv
    rwa [Finset.pair_comm w v] at this
  have h0 : g (j 0) = j' 0 := by
    rw [← hg (hseg 0 (by simp)), hj0, hj0', hend v (.inl rfl) (pair_centre_mem_derived he)]
  have h1 : g (j 1) = j' 1 := by
    rw [← hg (hseg 1 (by simp)), hj1, hj1', hend w (.inr rfl) hew]
  show f (j t) = j' t
  rw [hg (hseg t ht), apply_eq_combination j t, apply_eq_combination j' t, ← h0, ← h1]
  have h := Convex.combo_affine_apply (f := (g : E →ᵃ[ℝ] F)) (x := j 0) (y := j 1)
    (show (1 - t) + t = 1 by ring)
  simp only [ContinuousAffineMap.coe_toAffineMap] at h
  exact h

omit [FiniteDimensional ℝ E] [DecidableEq E] [DecidableEq F] in
/-- **The map at an end.** -/
theorem exists_endMap {U : Set E} {U' : Set F} (hU' : IsCompactPolyhedron U') {Γ : E × ℝ → E}
    {B : Set E} (hΓ : IsPiecewiseAffineBijOn Γ (U ×ˢ Icc (0 : ℝ) 1) B) {Γ' : F × ℝ → F}
    {B' : Set F} (hΓ' : IsPiecewiseAffineBijOn Γ' (U' ×ˢ Icc (0 : ℝ) 1) B') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) {H : E → F} {A : Set E} {A' : Set F}
    (hH : IsPiecewiseAffineBijOn H A A') (hlid : Γ '' (U ×ˢ {t}) ⊆ A)
    (himg : H '' (Γ '' (U ×ˢ {t})) = Γ' '' (U' ×ˢ {t})) :
    ∃ φ : E → F, IsPiecewiseAffineBijOn φ U U' ∧ ∀ u ∈ U, H (Γ (u, t)) = Γ' (φ u, t) := by
  classical
  obtain ⟨P, hP, rfl⟩ := hU'
  obtain ⟨k, hk, hkinv⟩ := ((isConvexUnion_space hP).prod_Icc 0 1).exists_inverse hΓ'
  have hlift : ∀ u ∈ U, ∃ u' ∈ P.space, H (Γ (u, t)) = Γ' (u', t) := fun u hu ↦ by
    obtain ⟨⟨u', t'⟩, ⟨hu', rfl⟩, h⟩ :=
      himg.subset (mem_image_of_mem H (mem_image_of_mem Γ (mk_mem_prod hu (mem_singleton t))))
    exact ⟨u', hu', h.symm⟩
  let φ : E → F := fun u ↦ (k (H (Γ (u, t)))).1
  have hφ : ∀ u ∈ U, φ u ∈ P.space ∧ H (Γ (u, t)) = Γ' (φ u, t) := fun u hu ↦ by
    obtain ⟨u', hu', h⟩ := hlift u hu
    have he : φ u = u' := by
      simp only [φ, h, hkinv.1 (mk_mem_prod hu' ht)]
    exact ⟨he ▸ hu', he ▸ h⟩
  have hmem : ∀ u ∈ U, Γ (u, t) ∈ A := fun u hu ↦
    hlid (mem_image_of_mem Γ (mk_mem_prod hu (mem_singleton t)))
  refine ⟨φ, ⟨?_, fun u hu ↦ (hφ u hu).1, fun a ha b hb h ↦ ?_, fun u' hu' ↦ ?_⟩,
    fun u hu ↦ (hφ u hu).2⟩
  · refine (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ F ℝ).toContinuousAffineMap univ).comp
      (hk.isPiecewiseAffineOn.comp (hH.isPiecewiseAffineOn.comp
        (hΓ.isPiecewiseAffineOn.comp ((isPiecewiseAffineOn_continuousAffineMap
          ((ContinuousAffineMap.id ℝ E).prod (ContinuousAffineMap.const ℝ E t)) U).congr
            fun _ _ ↦ rfl) fun u hu ↦ mk_mem_prod hu ht) hmem) fun u hu ↦ ?_) (mapsTo_univ _ _)
    obtain ⟨u', hu', h⟩ := hlift u hu
    show H (Γ (u, t)) ∈ B'
    exact h ▸ hΓ'.bijOn.mapsTo (mk_mem_prod hu' ht)
  · have h' := hH.bijOn.injOn (hmem a ha) (hmem b hb)
      (by rw [(hφ a ha).2, (hφ b hb).2, h])
    exact congrArg Prod.fst (hΓ.bijOn.injOn (mk_mem_prod ha ht) (mk_mem_prod hb ht) h')
  · obtain ⟨_, ⟨⟨u, t'⟩, ⟨hu, rfl⟩, rfl⟩, h⟩ :=
      himg.superset (mem_image_of_mem Γ' (mk_mem_prod hu' (mem_singleton t)))
    exact ⟨u, hu, congrArg Prod.fst (hΓ'.bijOn.injOn (mk_mem_prod (hφ u hu).1 ht)
      (mk_mem_prod hu' ht) ((hφ u hu).2.symm.trans h))⟩

end HandleCalculus
