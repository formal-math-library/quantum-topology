/-
The bijection of the blocks at corresponding edges of two shadows.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.DiscStraightening
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeClasses
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeEnds
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeTwists

/-!
# The blocks of edges

Let two 4-manifolds contain flat simple polyhedra as full subcomplexes, an isomorphism between
these respecting the centres.  Bijections of the blocks of the two ends of an edge that extend the
isomorphism, keep the orientation and carry the shared cells onto the corresponding ones extend to
a bijection of the blocks of the edge with these properties.

## Main results

* `HandleCalculus.exists_shadowEnd`: what a bijection at an end gives on the part around.
* `HandleCalculus.exists_edgeBlock`: the bijection of blocks.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet space_restrict IsVertexIso fullSet_derived
  centre_mem_iff)
open Canon.MarkedSphere (isConvexUnion_space)

namespace HandleCalculus

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [DecidableEq F]
  {K : SimplicialComplex ℝ E} {K' : SimplicialComplex ℝ F} {c c₁ : Finset E → E}
  {c' c₁' : Finset F → F} {hc : IsCentreMap K c} {hc' : IsCentreMap K' c'} {X : Set E} {X' : Set F}
  {f : E → F} {v w : E}

omit [FiniteDimensional ℝ E] in
/-- The cell shared by three blocks, as two meets. -/
theorem dualCell_inter_triple {T : SimplicialComplex ℝ E} (hc₁ : IsCentreMap T c₁) (z p y : E) :
    dualCell T c₁ {z, p} ∩ dualCell T c₁ {p, y} = dualCell T c₁ {z, p} ∩ dualCell T c₁ {z, y} := by
  rw [dualCell_inter hc₁, dualCell_inter hc₁]
  congr 1
  ext a
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

omit [FiniteDimensional ℝ E] in
/-- **An end.**  A bijection of the blocks of corresponding vertices that extends the isomorphism
and carries the shared cells onto each other is at the end of the prism a bijection of the parts
around the edges that extends the isomorphism and keeps the shared cells. -/
theorem exists_shadowEnd (hK' : K'.faces.Finite) (hc₁ : IsCentreMap (derived K c hc) c₁)
    (hc₁' : IsCentreMap (derived K' c' hc') c₁') {e : Finset E} {e' : Finset F}
    {Γ : E × ℝ → E} (hΓ : IsPiecewiseAffineBijOn Γ
      (chainSet (derived K c hc) c₁ (upChains K c e) ×ˢ Icc (0 : ℝ) 1)
      (dualCell (derived K c hc) c₁ {c e})) {Γ' : F × ℝ → F}
    (hΓ' : IsPiecewiseAffineBijOn Γ'
      (chainSet (derived K' c' hc') c₁' (upChains K' c' e') ×ˢ Icc (0 : ℝ) 1)
      (dualCell (derived K' c' hc') c₁' {c' e'}))
    {z : E} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hlid : Γ '' (chainSet (derived K c hc) c₁ (upChains K c e) ×ˢ {t}) =
      dualCell (derived K c hc) c₁ {z, c e})
    (hlid' : Γ' '' (chainSet (derived K' c' hc') c₁' (upChains K' c' e') ×ˢ {t}) =
      dualCell (derived K' c' hc') c₁' {f z, c' e'})
    (hmap : ∀ u ∈ chainSet (derived K c hc) c₁ (upChains K c e), u ∈ X → Γ (u, t) ∈ X ∧
      f u ∈ chainSet (derived K' c' hc') c₁' (upChains K' c' e') ∧ f (Γ (u, t)) = Γ' (f u, t))
    {H : E → F} (hH : IsPiecewiseAffineBijOn H (dualCell (derived K c hc) c₁ {z})
      (dualCell (derived K' c' hc') c₁' {f z}))
    (hHX : EqOn H f (X ∩ dualCell (derived K c hc) c₁ {z}))
    (hHe : H '' dualCell (derived K c hc) c₁ {z, c e} =
      dualCell (derived K' c' hc') c₁' {f z, c' e'}) :
    ∃ φ : E → F, IsPiecewiseAffineBijOn φ (chainSet (derived K c hc) c₁ (upChains K c e))
        (chainSet (derived K' c' hc') c₁' (upChains K' c' e')) ∧
      (∀ u ∈ chainSet (derived K c hc) c₁ (upChains K c e), H (Γ (u, t)) = Γ' (φ u, t)) ∧
      (∀ u ∈ chainSet (derived K c hc) c₁ (upChains K c e), u ∈ X → φ u = f u) ∧
      ∀ (y : E) (y' : F) (St : Set E) (St' : Set F),
        St ⊆ chainSet (derived K c hc) c₁ (upChains K c e) →
        St' ⊆ chainSet (derived K' c' hc') c₁' (upChains K' c' e') →
        Γ '' (St ×ˢ Icc (0 : ℝ) 1) = dualCell (derived K c hc) c₁ {c e, y} →
        Γ' '' (St' ×ˢ Icc (0 : ℝ) 1) = dualCell (derived K' c' hc') c₁' {c' e', y'} →
        H '' dualCell (derived K c hc) c₁ {z, y} = dualCell (derived K' c' hc') c₁' {f z, y'} →
        φ '' St = St' := by
  classical
  set U := chainSet (derived K c hc) c₁ (upChains K c e)
  set U' := chainSet (derived K' c' hc') c₁' (upChains K' c' e')
  have hA : dualCell (derived K c hc) c₁ {z, c e} ⊆ dualCell (derived K c hc) c₁ {z} :=
    dualCell_anti (by simp)
  obtain ⟨φ, hφ, hφH⟩ := exists_endMap (exists_complex_chainSet (finite_derived hK') hc₁' _)
    hΓ hΓ' ht hH (hlid ▸ hA) (by rw [hlid, hlid', hHe])
  refine ⟨φ, hφ, hφH, fun u hu huX ↦ ?_, fun y y' St St' hSt hSt' hcell hcell' hy ↦ ?_⟩
  · obtain ⟨hX₁, hfu, hf⟩ := hmap u hu huX
    have hmem : Γ (u, t) ∈ dualCell (derived K c hc) c₁ {z} :=
      hA (hlid.subset (mem_image_of_mem Γ (mk_mem_prod hu (mem_singleton t))))
    exact congrArg Prod.fst (hΓ'.bijOn.injOn (mk_mem_prod (hφ.bijOn.mapsTo hu) ht)
      (mk_mem_prod hfu ht) ((hφH u hu).symm.trans ((hHX ⟨hX₁, hmem⟩).trans hf)))
  · have hsub : U ×ˢ ({t} : Set ℝ) ⊆ U ×ˢ Icc (0 : ℝ) 1 :=
      prod_mono subset_rfl (singleton_subset_iff.2 ht)
    have hsub' : U' ×ˢ ({t} : Set ℝ) ⊆ U' ×ˢ Icc (0 : ℝ) 1 :=
      prod_mono subset_rfl (singleton_subset_iff.2 ht)
    have hmeet : Γ '' (St ×ˢ ({t} : Set ℝ)) =
        dualCell (derived K c hc) c₁ {z, c e} ∩ dualCell (derived K c hc) c₁ {z, y} := by
      rw [← dualCell_inter_triple hc₁, ← hlid, ← hcell,
        ← hΓ.bijOn.injOn.image_inter hsub (prod_mono hSt subset_rfl), prod_inter_prod,
        inter_eq_right.2 hSt, inter_eq_left.2 (singleton_subset_iff.2 ht : ({t} : Set ℝ) ⊆ Icc 0 1)]
    have hmeet' : Γ' '' (St' ×ˢ ({t} : Set ℝ)) =
        dualCell (derived K' c' hc') c₁' {f z, c' e'} ∩
          dualCell (derived K' c' hc') c₁' {f z, y'} := by
      rw [← dualCell_inter_triple hc₁', ← hlid', ← hcell',
        ← hΓ'.bijOn.injOn.image_inter hsub' (prod_mono hSt' subset_rfl), prod_inter_prod,
        inter_eq_right.2 hSt',
        inter_eq_left.2 (singleton_subset_iff.2 ht : ({t} : Set ℝ) ⊆ Icc 0 1)]
    have himg : Γ' '' ((φ '' St) ×ˢ ({t} : Set ℝ)) = Γ' '' (St' ×ˢ ({t} : Set ℝ)) := by
      rw [hmeet', ← hHe, ← hy, ← hH.bijOn.injOn.image_inter hA (dualCell_anti (by simp)), ← hmeet,
        prod_singleton, prod_singleton, image_image, image_image, image_image, image_image]
      exact image_congr fun u hu ↦ (hφH u (hSt hu)).symm
    have h := (hΓ'.bijOn.injOn.image_eq_image_iff
      ((prod_mono ((image_mono hSt).trans hφ.bijOn.image_eq.subset) subset_rfl).trans hsub')
      ((prod_mono hSt' subset_rfl).trans hsub')).1 himg
    ext a
    exact ⟨fun ha ↦ (h.subset (mk_mem_prod ha (mem_singleton t))).1,
      fun ha ↦ (h.superset (mk_mem_prod ha (mem_singleton t))).1⟩

/-- **The blocks of edges.**  Bijections of the blocks of the ends of an edge that extend the
isomorphism, keep the orientation and carry the cells shared with the blocks of the edges and
triangles onto each other extend to the blocks of the edge. -/
theorem exists_edgeBlock (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hK' : K'.IsCombinatorialManifoldWithBoundary 4) (ω : K.Orientation 4) (ω' : K'.Orientation 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hX' : IsFlatSimpleSubpolyhedron X' K'.space)
    (hfull : fullSet K X = X) (hfull' : fullSet K' X' = X')
    (hiso : IsVertexIso f (restrict K X) (restrict K' X'))
    (hf : IsPiecewiseAffineBijOn f X X')
    (haff : ∀ s ∈ (restrict K X).faces, ∃ g : E →ᴬ[ℝ] F, EqOn f g (convexHull ℝ (s : Set E)))
    (hcc : ∀ s ∈ (restrict K X).faces, c' (s.image f) = f (c s))
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hc₁' : IsCentreMap (derived K' c' hc') c₁')
    (hcent : ∀ r ∈ (restrict (derived K c hc) X).faces, c₁' (r.image f) = f (c₁ r))
    (hvw : v ≠ w) (he : ({v, w} : Finset E) ∈ K.faces)
    (heX : (({v, w} : Finset E) : Set E) ⊆ X) {Hv Hw : E → F}
    (hHv : IsPiecewiseAffineBijOn Hv (dualCell (derived K c hc) c₁ {v})
      (dualCell (derived K' c' hc') c₁' {f v}))
    (hHvX : EqOn Hv f (X ∩ dualCell (derived K c hc) c₁ {v}))
    (hHvs : HasSign ω ω' Hv (dualCell (derived K c hc) c₁ {v}) 1)
    (hHvp : ∀ τ ∈ K.faces, {v} ⊂ τ → (τ : Set E) ⊆ X →
      Hv '' dualCell (derived K c hc) c₁ {v, c τ} =
        dualCell (derived K' c' hc') c₁' {f v, f (c τ)})
    (hHw : IsPiecewiseAffineBijOn Hw (dualCell (derived K c hc) c₁ {w})
      (dualCell (derived K' c' hc') c₁' {f w}))
    (hHwX : EqOn Hw f (X ∩ dualCell (derived K c hc) c₁ {w}))
    (hHws : HasSign ω ω' Hw (dualCell (derived K c hc) c₁ {w}) 1)
    (hHwp : ∀ τ ∈ K.faces, {w} ⊂ τ → (τ : Set E) ⊆ X →
      Hw '' dualCell (derived K c hc) c₁ {w, c τ} =
        dualCell (derived K' c' hc') c₁' {f w, f (c τ)}) :
    ∃ H : E → F, IsPiecewiseAffineBijOn H (dualCell (derived K c hc) c₁ {c {v, w}})
        (dualCell (derived K' c' hc') c₁' {f (c {v, w})}) ∧
      EqOn H f (X ∩ dualCell (derived K c hc) c₁ {c {v, w}}) ∧
      EqOn H Hv (dualCell (derived K c hc) c₁ {v, c {v, w}}) ∧
      EqOn H Hw (dualCell (derived K c hc) c₁ {w, c {v, w}}) ∧
      HasSign ω ω' H (dualCell (derived K c hc) c₁ {c {v, w}}) 1 ∧
      ∀ τ ∈ K.faces, {v, w} ⊂ τ → (τ : Set E) ⊆ X →
        H '' dualCell (derived K c hc) c₁ {c {v, w}, c τ} =
          dualCell (derived K' c' hc') c₁' {f (c {v, w}), f (c τ)} := by
  classical
  have hKc : ∀ s ∈ K.faces, s.card ≤ 5 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hK hs
  have hK'c : ∀ s ∈ K'.faces, s.card ≤ 5 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hK' hs
  have hinj : InjOn f X := hf.bijOn.injOn
  obtain ⟨hiso₁, haff₁⟩ := derived_isVertexIso hc hc' hfull hfull' hiso haff hcc
  have himg : ({v, w} : Finset E).image f = {f v, f w} := by
    rw [Finset.image_insert, Finset.image_singleton]
  obtain ⟨he', heX'⟩ : ({f v, f w} : Finset F) ∈ K'.faces ∧
      (({f v, f w} : Finset F) : Set F) ⊆ X' := himg ▸ hiso.image_mem ⟨he, heX⟩
  have hvX : v ∈ X := heX (by simp)
  have hwX : w ∈ X := heX (by simp)
  have hfvw : f v ≠ f w := fun h ↦ hvw (hinj hvX hwX h)
  have hp' : c' {f v, f w} = f (c {v, w}) := himg ▸ hcc _ ⟨he, heX⟩
  rw [← hp']
  obtain ⟨hv, hw⟩ := singleton_mem_of_pair he
  obtain ⟨⟨q, hq⟩, -⟩ := exists_upperLink_triangles (hc := hc) hK.1 hX hfull hvw he heX
  obtain ⟨⟨q', hq'⟩, -⟩ := exists_upperLink_triangles (hc := hc') hK'.1 hX' hfull' hfvw he' heX'
  obtain ⟨j, Γ, hj0, hj1, hjm, hΓ, hval, hlid0, hlid1, hbase, hcells⟩ :=
    exists_edgeProduct hK.1 hvw he hc₁
  obtain ⟨j', Γ', hj0', hj1', -, hΓ', hval', hlid0', hlid1', -, hcells'⟩ :=
    exists_edgeProduct hK'.1 hfvw he' hc₁'
  set e : Finset E := {v, w}
  set e' : Finset F := {f v, f w}
  set U := chainSet (derived K c hc) c₁ (upChains K c e)
  set U' := chainSet (derived K' c' hc') c₁' (upChains K' c' e')
  set R := chainSet (derived K c hc) c₁ (upChains K c e \ {{c e}})
  have hmap : ∀ u ∈ U, u ∈ X → ∀ t ∈ Icc (0 : ℝ) 1,
      Γ (u, t) ∈ X ∧ f u ∈ U' ∧ f (Γ (u, t)) = Γ' (f u, t) := fun u hu huX t ht ↦
    edgeProduct_map hK.1 hfull hiso hinj hcc he heX (haff _ ⟨he, heX⟩) hK'.1 hiso₁ haff₁ hcent
      hj0 hj1 hjm hΓ hval hj0' hj1' hΓ' hval' hu huX ht
  -- the maps at the ends
  have hsub : ∀ z, (z = v ∨ z = w) → ({z} : Finset E) ⊂ e := fun z hz ↦ by
    refine Finset.ssubset_iff_subset_ne.2 ⟨by rcases hz with rfl | rfl <;> simp [e], fun h ↦ ?_⟩
    have h' := congrArg Finset.card h
    simp [e, hvw] at h'
  obtain ⟨φv, hφv, hφvH, hφvX, hφvS⟩ := exists_shadowEnd hK'.1 hc₁ hc₁' hΓ hΓ' (t := 0)
    (by simp) hlid0 hlid0' (fun u hu huX ↦ hmap u hu huX 0 (by simp)) hHv hHvX
    (by rw [hp']; exact hHvp e he (hsub v (.inl rfl)) heX)
  obtain ⟨φw, hφw, hφwH, hφwX, hφwS⟩ := exists_shadowEnd hK'.1 hc₁ hc₁' hΓ hΓ' (t := 1)
    (by simp) hlid1 hlid1' (fun u hu huX ↦ hmap u hu huX 1 (by simp)) hHw hHwX
    (by rw [hp']; exact hHwp e he (hsub w (.inr rfl)) heX)
  obtain ⟨PU, hPU, hPUs⟩ := exists_complex_chainSet (finite_derived hK.1) hc₁ (upChains K c e)
  obtain ⟨kv, hkv, hkvinv⟩ := exists_symm_space hPU (hPUs.symm ▸ hφv)
  rw [hPUs] at hkv hkvinv
  set χ := kv ∘ φw
  have hχ : IsPiecewiseAffineBijOn χ U U := hkv.comp hφw
  have hφχ : ∀ u ∈ U, φv (χ u) = φw u := fun u hu ↦ hkvinv.2 (hφw.bijOn.mapsTo hu)
  have hχX : ∀ u ∈ U, u ∈ X → χ u = u := fun u hu huX ↦ by
    simp only [χ, Function.comp_apply]
    rw [hφwX u hu huX, ← hφvX u hu huX]
    exact hkvinv.1 hu
  -- the product with the map at the first end
  obtain ⟨kΓ, hkΓ, hkΓinv⟩ := ((isConvexUnion_space hPU).prod_Icc 0 1).exists_inverse
    (t := dualCell (derived K c hc) c₁ {c e}) (φ := Γ) (by rw [hPUs]; exact hΓ)
  rw [hPUs] at hkΓ hkΓinv
  set Pv : E → F := Γ' ∘ Prod.map φv id ∘ kΓ
  have hPv : IsPiecewiseAffineBijOn Pv (dualCell (derived K c hc) c₁ {c e})
      (dualCell (derived K' c' hc') c₁' {c' e'}) :=
    hΓ'.comp ((IsPiecewiseAffineBijOn.prodMap' hφv ⟨isPiecewiseAffineOn_continuousAffineMap
      (ContinuousAffineMap.id ℝ ℝ) _, bijOn_id _⟩).comp hkΓ)
  have hPvΓ : ∀ u ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, Pv (Γ (u, t)) = Γ' (φv u, t) := fun u hu t ht ↦ by
    simp only [Pv, Function.comp_apply, hkΓinv.1 (mk_mem_prod hu ht)]
    rfl
  -- orientations
  obtain ⟨PB, hPBf, hPBs⟩ := isCompactPolyhedron_dualCell (T := derived K c hc) (c := c₁)
    (s := {c e}) (finite_derived hK.1)
  obtain ⟨PB', hPB'f, hPB's⟩ := isCompactPolyhedron_dualCell (T := derived K' c' hc') (c := c₁')
    (s := {c' e'}) (finite_derived hK'.1)
  obtain ⟨q₁, ρ, hq₁, hρ, -, hρq⟩ := exists_reflection_points (P := (∅ : Set E))
    (finite_upperLink hK.1) hq (empty_subset _) finite_empty (by simp)
  obtain ⟨PM, -, -, hPM, hconn, hPMs, -⟩ :=
    exists_edgeReflection hK.1 he hc₁ hq₁ hKc ω hΓ hρ hρq
  have hPMK : PM.space ⊆ K.space :=
    hPMs ▸ (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.le
  have hB'K : dualCell (derived K' c' hc') c₁' {c' e'} ⊆ K'.space :=
    (dualCell_subset_space hc₁').trans (isSubdivision_derived hc').space_eq.le
  have hadj : ∀ z t H, t ∈ Icc (0 : ℝ) 1 → z ∈ X → ({z} : Finset E) ∈ K.faces →
      Γ '' (U ×ˢ {t}) = dualCell (derived K c hc) c₁ {z, c e} →
      Γ' '' (U' ×ˢ {t}) = dualCell (derived K' c' hc') c₁' {f z, c' e'} →
      IsPiecewiseAffineBijOn H (dualCell (derived K c hc) c₁ {z})
        (dualCell (derived K' c' hc') c₁' {f z}) →
      HasSign ω ω' H (dualCell (derived K c hc) c₁ {z}) 1 →
      H '' dualCell (derived K c hc) c₁ {z, c e} =
        dualCell (derived K' c' hc') c₁' {f z, c' e'} →
      ∀ G : E → F, IsPiecewiseAffineBijOn G (dualCell (derived K c hc) c₁ {c e})
          (dualCell (derived K' c' hc') c₁' {c' e'}) →
        (∀ u ∈ U, G (Γ (u, t)) = H (Γ (u, t))) →
        ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
          HasSign ω ω' G (dualCell (derived K c hc) c₁ {c e}) ε → ε = 1 := by
    intro z t H ht hzX hz hlid hlid' hH hHs hHe G hG heq ε hε hs
    obtain ⟨A, hA, hAs⟩ := exists_vertexManifold hK.1 hX hfull hc₁ hz hzX
    obtain ⟨C, hC, hCs, hCc, hCtop⟩ := exists_edgeLid hK.1 he hc₁ hq hΓ ht
    rw [← hPMs] at hG hs
    rw [← hAs] at hH hHs
    refine HasSign.eq_of_adjacent (m := 3) hK.1 hK'.1 hKc hK'c hA hPM hC hCc hCtop ?_
      (hAs ▸ (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.le) hPMK
      ((dualCell_subset_space hc₁').trans (isSubdivision_derived hc').space_eq.le) hB'K
      hH hG ?_ ?_ (.inl rfl) hε hHs hs
    · rw [hPMs, hAs, hCs, hlid, dualCell_inter hc₁, ← Finset.insert_eq]
    · rw [hCs]
      rintro _ ⟨⟨u, t'⟩, ⟨hu, rfl⟩, rfl⟩
      exact (heq u hu).symm
    · rw [dualCell_inter hc₁', ← Finset.insert_eq, hCs, hlid, hHe]
  have hHve := hHvp e he (hsub v (.inl rfl)) heX
  have hHwe := hHwp e he (hsub w (.inr rfl)) heX
  rw [← hp'] at hHve hHwe
  obtain ⟨ε, hε, hPvs, -⟩ := exists_hasSign (m := 3) hK.1 hK'.1 hKc hK'c ω ω' hPM hconn hPMK
    hPB'f (hPB's ▸ hB'K) (g := Pv) (by rw [hPMs, hPB's]; exact hPv)
  rw [hPMs] at hPvs
  obtain rfl := hadj v 0 Hv (by simp) hvX hv hlid0 hlid0' hHv hHvs hHve Pv hPv
    (fun u hu ↦ by rw [hPvΓ u hu 0 (by simp), hφvH u hu]) ε hε hPvs
  have hχtop : ∀ G : E → E, IsPiecewiseAffineBijOn G (dualCell (derived K c hc) c₁ {c e})
      (dualCell (derived K c hc) c₁ {c e}) →
      (∀ u ∈ U, G (Γ (u, 1)) = Γ (χ u, 1)) → ∀ δ : ℝ, (δ = 1 ∨ δ = -1) →
        HasSign ω ω G (dualCell (derived K c hc) c₁ {c e}) δ → δ = 1 := by
    intro G hG htop δ hδ hs
    have hcomp : HasSign ω ω' (Pv ∘ G) (dualCell (derived K c hc) c₁ {c e}) (δ * 1) := by
      rw [← hPBs] at hG hs hPvs ⊢
      exact hs.comp_bijOn (m := 3) hK.1 hK.1 hKc hKc hPBf hPBf
        (hPBs ▸ (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.le)
        (hPBs ▸ (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.le) hG
        (hPBs ▸ hPv).isPiecewiseAffineOn hPvs
    rw [mul_one] at hcomp
    exact hadj w 1 Hw (by simp) hwX hw hlid1 hlid1' hHw hHws hHwe _ (hPv.comp hG) (fun u hu ↦ by
      rw [Function.comp_apply, htop u hu, hPvΓ _ (hχ.bijOn.mapsTo hu) 1 (by simp), hφχ u hu,
        hφwH u hu]) δ hδ hcomp
  -- the map of the sphere
  have hE := isPiecewiseAffineBijOn_eraseMap_upRim he hK.1 hc₁
  obtain ⟨PR, hPR, hPRs⟩ :=
    exists_complex_chainSet (finite_derived hK.1) hc₁ (upChains K c e \ {{c e}})
  obtain ⟨i, hi, hiinv⟩ := exists_symm_space hPR (hPRs.symm ▸ hE)
  rw [hPRs] at hi hiinv
  have hχR : χ '' R = R := image_upRim hK.1 he hc₁ hq hK.1 he hc₁ hq hχ
  have hRU : R ⊆ U := chainSet_mono sdiff_subset
  have hχRR : IsPiecewiseAffineBijOn χ R R :=
    ⟨hχ.isPiecewiseAffineOn.mono hRU, by
      have h := (hχ.bijOn.injOn.mono hRU).bijOn_image
      rwa [hχR] at h⟩
  set ψ := eraseMap e hc₁ ∘ χ ∘ i
  have hψS : IsPiecewiseAffineBijOn ψ (upperLink K c hc e).space (upperLink K c hc e).space :=
    hE.comp (hχRR.comp hi)
  have hψ : ∀ y ∈ R, ψ (eraseMap e hc₁ y) = eraseMap e hc₁ (χ y) := fun y hy ↦ by
    simp only [ψ, Function.comp_apply, hiinv.1 hy]
  have hpoint : ∀ τ ∈ K.faces, e ⊂ τ → (τ : Set E) ⊆ X → ψ (c τ) = c τ := fun τ hτ heτ hτX ↦ by
    obtain ⟨hpair, hy, hyE⟩ := centre_pair_mem_upRim hc₁ he hτ heτ
    have hyX : c₁ {c e, c τ} ∈ X := by
      refine (centre_mem_iff hc₁ (fullSet_derived hc hfull) hpair).2 ?_
      rw [Finset.coe_insert, Finset.coe_singleton, insert_subset_iff, singleton_subset_iff]
      exact ⟨(centre_mem_iff hc hfull he).2 heX, (centre_mem_iff hc hfull hτ).2 hτX⟩
    conv_lhs => rw [← hyE]
    rw [hψ _ hy, hχX _ (hRU hy) hyX, hyE]
  have hclass := isotopicToId_endMap hK ω hX hfull hc₁ hvw he heX hq hΓ hlid0 hlid1 hbase hχ
    hχtop hψS hψ hpoint
  -- the cells of the triangles
  have htri : ∀ τ ∈ K.faces, e ⊂ τ → (τ : Set E) ⊆ X → τ.card = 3 := fun τ hτ heτ hτX ↦ by
    refine le_antisymm (card_le_three_of_subset hfull hX.1 hτ hτX) ?_
    have := Finset.card_lt_card heτ
    simp only [e, Finset.card_pair hvw] at this
    omega
  have hstar : ∀ τ ∈ K.faces, e ⊂ τ → (τ : Set E) ⊆ X → ∀ St,
      St = chainSet (derived K c hc) c₁ {b ∈ upChains K c e | c τ ∈ b} →
      χ '' St = St ∧ Γ' '' ((φv '' St) ×ˢ Icc (0 : ℝ) 1) =
        dualCell (derived K' c' hc') c₁' {c' e', f (c τ)} := by
    rintro τ hτ heτ hτX _ rfl
    have hτ' : τ.image f ∈ K'.faces := (hiso.image_mem ⟨hτ, hτX⟩).1
    have hcell' := hcells' (τ.image f) hτ' (himg ▸ Finset.image_subset_image heτ.subset)
    rw [hcc τ ⟨hτ, hτX⟩] at hcell'
    have hSt : chainSet (derived K c hc) c₁ {b ∈ upChains K c e | c τ ∈ b} ⊆ U :=
      chainSet_mono (sep_subset _ _)
    have hv' := hφvS (c τ) (f (c τ)) _ _ hSt (chainSet_mono (sep_subset _ _))
      (hcells τ hτ heτ.subset) hcell' (hHvp τ hτ ((hsub v (.inl rfl)).trans heτ) hτX)
    have hw' := hφwS (c τ) (f (c τ)) _ _ hSt (chainSet_mono (sep_subset _ _))
      (hcells τ hτ heτ.subset) hcell' (hHwp τ hτ ((hsub w (.inr rfl)).trans heτ) hτX)
    refine ⟨?_, by rw [hv']; exact hcell'⟩
    rw [show χ = kv ∘ φw from rfl, image_comp, hw', ← hv']
    exact (hkvinv.1.mono hSt).image_image
  -- straightened
  have hP : ∀ p ∈ c '' {τ ∈ K.faces | e ⊂ τ ∧ (τ : Set E) ⊆ X},
      ({p} : Finset E) ∈ (upperLink K c hc e).faces := by
    rintro _ ⟨τ, ⟨hτ, heτ, -⟩, rfl⟩
    exact singleton_mem_upperLink hτ heτ
  obtain ⟨H, hH, hH01, hHP, hHD⟩ := exists_straightened (finite_upperLink hK.1)
    (isCentreMap_upperLink hc₁) hP
    (by
      rintro _ ⟨τ, ⟨hτ, h₁, h₂⟩, rfl⟩ _ ⟨σ, ⟨hσ, h₁', h₂'⟩, rfl⟩ h
      exact eq_of_pair_mem_upperLink hτ hσ ((htri τ hτ h₁ h₂).trans (htri σ hσ h₁' h₂').symm) h)
    (by
      rintro _ ⟨τ, ⟨hτ, h₁, h₂⟩, rfl⟩
      obtain ⟨σ, hσ, hτσ, hσc⟩ := exists_topFace (m := 3) hK hτ
      exact nonempty_upperLink_upperLink hc₁ h₁ hτ hσ
        (hτσ.ssubset_of_ne fun h ↦ by rw [← h, htri τ hτ h₁ h₂] at hσc; omega))
    hψS
    (by
      rintro _ ⟨τ, ⟨hτ, h₁, h₂⟩, rfl⟩
      have hSt : chainSet (derived K c hc) c₁ {b ∈ upChains K c e | c τ ∈ b} ⊆ R :=
        chainSet_mono fun b hb ↦ ⟨hb.1, fun h ↦ h₁.ne' (hc.injOn hτ he
          (Finset.mem_singleton.1 (mem_singleton_iff.1 h ▸ hb.2)))⟩
      rw [← image_eraseMap_upStar hK.1 he hc₁ hτ h₁, image_comp, image_comp,
        (hiinv.1.mono hSt).image_image, (hstar τ hτ h₁ h₂ _ rfl).1])
    hclass
  obtain ⟨g, hg, hgX, hg0, hg1, hgcells, -⟩ := exists_edgeTwist hK.1 hfull hX.1 hc₁ hvw he heX hq hΓ
    hval hbase hcells hχ hχX hH hH01 hψ
    (fun τ hτ h₁ h₂ t ht ↦ hHP _ ⟨τ, ⟨hτ, h₁, h₂⟩, rfl⟩ t ht)
    (fun τ hτ h₁ h₂ ↦ hHD _ ⟨τ, ⟨hτ, h₁, h₂⟩, rfl⟩)
  have hH₀v : ∀ u ∈ U, (Pv ∘ g) (Γ (u, 0)) = Hv (Γ (u, 0)) := fun u hu ↦ by
    rw [Function.comp_apply, hg0 u hu, hPvΓ u hu 0 (by simp), hφvH u hu]
  refine ⟨Pv ∘ g, hPv.comp hg, fun x hx ↦ ?_, ?_, ?_, ?_, fun τ hτ heτ hτX ↦ ?_⟩
  · show Pv (g x) = f x
    rw [hgX hx]
    obtain ⟨⟨u, t⟩, ⟨hu, ht⟩, rfl⟩ := hΓ.bijOn.surjOn hx.2
    have huX : u ∈ X := by
      have h := (isPiecewiseAffineBijOn_splitMap_fullSet he hK.1 hc₁ heX).bijOn.mapsTo
        ⟨hfull.symm ▸ hx.1, hx.2⟩
      rw [hval u hu t ht] at h
      rw [← hfull, fullSet_eq_chainSet_derived hc hc₁]
      exact chainSet_mono (fun b hb ↦ hb.2) h.2
    show Pv (Γ (u, t)) = f (Γ (u, t))
    rw [hPvΓ u hu t ht, hφvX u hu huX, (hmap u hu huX t ht).2.2]
  · rw [← hlid0]
    rintro _ ⟨⟨u, t⟩, ⟨hu, rfl⟩, rfl⟩
    exact hH₀v u hu
  · rw [← hlid1]
    rintro _ ⟨⟨u, t⟩, ⟨hu, rfl⟩, rfl⟩
    rw [Function.comp_apply, hg1 u hu, hPvΓ _ (hχ.bijOn.mapsTo hu) 1 (by simp), hφχ u hu,
      hφwH u hu]
  · obtain ⟨δ, hδ, hs, -⟩ := exists_hasSign (m := 3) hK.1 hK'.1 hKc hK'c ω ω' hPM hconn hPMK
      hPB'f (hPB's ▸ hB'K) (g := Pv ∘ g) (by rw [hPMs, hPB's]; exact hPv.comp hg)
    rw [hPMs] at hs
    obtain rfl := hadj v 0 Hv (by simp) hvX hv hlid0 hlid0' hHv hHvs hHve _ (hPv.comp hg) hH₀v
      δ hδ hs
    exact hs
  · obtain ⟨-, h⟩ := hstar τ hτ heτ hτX _ rfl
    rw [image_comp, hgcells τ hτ heτ hτX, ← h, ← hcells τ hτ heτ.subset, ← image_comp]
    have hSt : chainSet (derived K c hc) c₁ {b ∈ upChains K c e | c τ ∈ b} ⊆ U :=
      chainSet_mono (sep_subset _ _)
    rw [image_congr (f := Pv ∘ Γ) (g := Γ' ∘ Prod.map φv id) fun z
        (hz : z ∈ chainSet (derived K c hc) c₁ {b ∈ upChains K c e | c τ ∈ b} ×ˢ Icc (0 : ℝ) 1) ↦
        hPvΓ z.1 (hSt hz.1) z.2 hz.2,
      image_comp, prodMap_image_prod, image_id]

end HandleCalculus
