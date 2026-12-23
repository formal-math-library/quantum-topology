/-
The block of an edge as a prism over its part around the edge.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeSegment
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.RimCells
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.CubeSphere

/-!
# The prism of an edge block

The block of an edge is the product of the part around the edge and of the segment inside, whose
ends are shared with the blocks of the ends of the edge.  When the part around is a ball this
makes the block a manifold, and a reflection of the sphere around the edge gives a bijection of
the block that reverses the orientation.

## Main results

* `HandleCalculus.exists_edgeProduct`: the prism.
* `HandleCalculus.exists_upManifold`, `HandleCalculus.exists_edgeLid`: the manifolds.
* `HandleCalculus.exists_edgeReflection`: the reflection.
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict space_restrict)
open Canon.MarkedSphere (isConvexUnion_space)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c}
  {v w : E}

omit [FiniteDimensional ℝ E] [DecidableEq E] in
/-- Products of piecewise affine bijections. -/
theorem IsPiecewiseAffineBijOn.prodMap' {G E' G' : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ G]
    {f : E → E'} {g : G → G'} {A : Set E} {A' : Set E'} {B : Set G} {B' : Set G'}
    (hf : IsPiecewiseAffineBijOn f A A') (hg : IsPiecewiseAffineBijOn g B B') :
    IsPiecewiseAffineBijOn (Prod.map f g) (A ×ˢ B) (A' ×ˢ B') :=
  ⟨(hf.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.fst ℝ E G).toContinuousAffineMap _) fun _ hz ↦ hz.1).prodMk
    (hg.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
      (ContinuousLinearMap.snd ℝ E G).toContinuousAffineMap _) fun _ hz ↦ hz.2),
    hf.bijOn.prodMap hg.bijOn⟩

omit [FiniteDimensional ℝ E] in
/-- A chain set is the space of a finite complex. -/
theorem exists_complex_chainSet {T : SimplicialComplex ℝ E} (hT : T.faces.Finite)
    (hc : IsCentreMap T c) (S : Set (Finset E)) :
    ∃ P : SimplicialComplex ℝ E, P.faces.Finite ∧ P.space = chainSet T c S :=
  ⟨restrict (derived T c hc) _, (finite_derived hT).subset fun _ hs ↦ hs.1,
    space_restrict.trans (chainSet_eq_fullSet_derived hc).symm⟩

variable (hK : K.faces.Finite) (hvw : v ≠ w) (he : ({v, w} : Finset E) ∈ K.faces)
  (hc₁ : IsCentreMap (derived K c hc) c₁)
include hK hvw he

/-- **The prism.** -/
theorem exists_edgeProduct :
    ∃ (j : ℝ →ᴬ[ℝ] E) (Γ : E × ℝ → E),
      j 0 = c₁ {c {v, w}, v} ∧ j 1 = c₁ {c {v, w}, w} ∧
      MapsTo j (Icc (0 : ℝ) 1) (chainSet (derived K c hc) c₁ (lowChains K c {v, w})) ∧
      IsPiecewiseAffineBijOn Γ
        (chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ Icc (0 : ℝ) 1)
        (dualCell (derived K c hc) c₁ {c {v, w}}) ∧
      (∀ u ∈ chainSet (derived K c hc) c₁ (upChains K c {v, w}), ∀ t ∈ Icc (0 : ℝ) 1,
        splitMap {v, w} hc₁ (Γ (u, t)) = (j t, u)) ∧
      Γ '' (chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ {0}) =
        dualCell (derived K c hc) c₁ {v, c {v, w}} ∧
      Γ '' (chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ {1}) =
        dualCell (derived K c hc) c₁ {w, c {v, w}} ∧
      Γ '' (chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ {0} ∪
          chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ {1} ∪
          chainSet (derived K c hc) c₁ (upChains K c {v, w} \ {{c {v, w}}}) ×ˢ Icc (0 : ℝ) 1) =
        (upperLink (derived K c hc) c₁ hc₁ {c {v, w}}).space ∧
      ∀ τ ∈ K.faces, {v, w} ⊆ τ →
        Γ '' (chainSet (derived K c hc) c₁ {b ∈ upChains K c {v, w} | c τ ∈ b} ×ˢ Icc (0 : ℝ) 1) =
          dualCell (derived K c hc) c₁ {c {v, w}, c τ} := by
  classical
  obtain ⟨j, hj0, hj1, -, hj⟩ := exists_segmentChart hvw he hc₁
  set U := chainSet (derived K c hc) c₁ (upChains K c {v, w})
  set L := chainSet (derived K c hc) c₁ (lowChains K c {v, w})
  obtain ⟨P, hP, hPs⟩ := isCompactPolyhedron_dualCell (T := derived K c hc) (c := c₁)
    (s := {c {v, w}}) (finite_derived hK)
  have hσ := isPiecewiseAffineBijOn_splitMap_dualCell he hK hc₁
  obtain ⟨k, hk, hkinv⟩ := exists_symm_space hP (hPs.symm ▸ hσ)
  rw [hPs] at hk hkinv
  have hswap : IsPiecewiseAffineBijOn (fun z : E × ℝ ↦ (j z.2, z.1)) (U ×ˢ Icc (0 : ℝ) 1)
      (L ×ˢ U) := by
    refine ⟨((isPiecewiseAffineOn_continuousAffineMap j _).comp
        (isPiecewiseAffineOn_continuousAffineMap
          (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap _) fun z hz ↦ hz.2).prodMk
      (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _),
      fun z hz ↦ ⟨hj.bijOn.mapsTo hz.2, hz.1⟩, fun a ha b hb h ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact Prod.ext h₂ (hj.bijOn.injOn ha.2 hb.2 h₁)
    · obtain ⟨t, ht, hte⟩ := hj.bijOn.surjOn hz.1
      exact ⟨(z.2, t), ⟨hz.2, ht⟩, Prod.ext hte rfl⟩
  let Γ : E × ℝ → E := k ∘ fun z ↦ (j z.2, z.1)
  have hval : ∀ u ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, splitMap {v, w} hc₁ (Γ (u, t)) = (j t, u) :=
    fun u hu t ht ↦ hkinv.2 ⟨hj.bijOn.mapsTo ht, hu⟩
  have himg : ∀ {A : Set E} {S : Set (E × ℝ)}, A ⊆ dualCell (derived K c hc) c₁ {c {v, w}} →
      (fun z : E × ℝ ↦ (j z.2, z.1)) '' S = splitMap {v, w} hc₁ '' A → Γ '' S = A :=
    fun hA h ↦ by rw [image_comp, h]; exact (hkinv.1.mono hA).image_image
  have hswapimg : ∀ (S : Set E) (T : Set ℝ),
      (fun z : E × ℝ ↦ (j z.2, z.1)) '' (S ×ˢ T) = (j '' T) ×ˢ S := fun S T ↦ by
    ext ⟨a, b⟩
    simp only [mem_image, mem_prod, Prod.exists, Prod.mk.injEq]
    exact ⟨fun ⟨s, t, ⟨hs, ht⟩, h₁, h₂⟩ ↦ ⟨⟨t, ht, h₁⟩, h₂ ▸ hs⟩,
      fun ⟨⟨t, ht, h₁⟩, hb⟩ ↦ ⟨b, t, ⟨hb, ht⟩, h₁, rfl⟩⟩
  have hlid : ∀ {z u : E}, z ≠ u → ({v, w} : Finset E) = {z, u} → ∀ t : ℝ,
      j t = c₁ {c {v, w}, z} →
      Γ '' (U ×ˢ {t}) = dualCell (derived K c hc) c₁ {z, c {v, w}} := by
    intro z u hzu hezu t hjt
    have he' : ({z, u} : Finset E) ∈ K.faces := hezu ▸ he
    have hz := (singleton_mem_of_pair he').1
    have hsub : ({z} : Finset E) ⊆ {v, w} := hezu.symm ▸ by simp
    have h := isPiecewiseAffineBijOn_splitMap_of_subset he hK hc₁ hz hsub
    rw [hc.apply_singleton hz, Finset.pair_comm (c {v, w}) z] at h
    refine himg (dualCell_anti (by simp)) ?_
    rw [hswapimg, image_singleton, hjt, h.bijOn.image_eq]
    have hstar := chainSet_lowStar hzu he' hc₁
    rw [← hezu] at hstar
    rw [hstar]
  refine ⟨j, Γ, hj0, hj1, hj.bijOn.mapsTo, hk.comp hswap, hval, hlid hvw rfl 0 hj0,
    hlid hvw.symm (Finset.pair_comm v w) 1 hj1, ?_, fun τ hτ hle ↦ ?_⟩
  · -- the base
    rw [space_upperLink_eq_union he hc₁]
    have h₁ : chainSet (derived K c hc) c₁
        (splitChains c {v, w} (lowChains K c {v, w} \ {{c {v, w}}}) (upChains K c {v, w})) =
        dualCell (derived K c hc) c₁ {v, c {v, w}} ∪ dualCell (derived K c hc) c₁ {w, c {v, w}} := by
      rw [space_upperLink_lowRim he hc₁]
      obtain ⟨hv, hw⟩ := singleton_mem_of_pair he
      have hsubs : ∀ {z}, (z = v ∨ z = w) → ({z} : Finset E) ⊂ {v, w} := fun {z} hz ↦ by
        refine Finset.ssubset_iff_subset_ne.2 ⟨by rcases hz with rfl | rfl <;> simp, fun h ↦ ?_⟩
        have h' := congrArg Finset.card h
        simp [hvw] at h'
      refine Subset.antisymm (iUnion₂_subset fun τ hτ ↦ ?_) (union_subset ?_ ?_)
      · obtain ⟨z, hz⟩ := K.nonempty_of_mem_faces hτ.1
        have hcard := Finset.card_lt_card hτ.2
        rw [Finset.card_pair hvw] at hcard
        obtain rfl : τ = {z} := Finset.eq_singleton_iff_unique_mem.2
          ⟨hz, fun y hy ↦ Finset.card_le_one.1 (by omega) y hy z hz⟩
        rw [hc.apply_singleton hτ.1]
        rcases Finset.mem_insert.1 (hτ.2.subset hz) with rfl | hzw
        · rw [Finset.pair_comm]; exact subset_union_left
        · rw [Finset.mem_singleton.1 hzw, Finset.pair_comm]; exact subset_union_right
      · refine subset_iUnion₂_of_subset {v} ⟨hv, hsubs (.inl rfl)⟩ ?_
        rw [hc.apply_singleton hv, Finset.pair_comm]
      · refine subset_iUnion₂_of_subset {w} ⟨hw, hsubs (.inr rfl)⟩ ?_
        rw [hc.apply_singleton hw, Finset.pair_comm]
    rw [image_union, image_union, hlid hvw rfl 0 hj0,
      hlid hvw.symm (Finset.pair_comm v w) 1 hj1, h₁]
    congr 1
    have h := isPiecewiseAffineBijOn_splitMap (hc₁ := hc₁) he hK subset_rfl
      (SA := lowChains K c {v, w}) (SB := upChains K c {v, w} \ {{c {v, w}}}) sdiff_subset
    refine himg (fun x hx ↦ ?_) ?_
    · rw [dualCell_eq_splitChains he]
      refine chainSet_mono (S' := splitChains c {v, w} (lowChains K c {v, w}) (upChains K c {v, w}))
        (fun r (hr : r ∈ splitChains c {v, w} (lowChains K c {v, w})
          (upChains K c {v, w} \ {{c {v, w}}})) ↦ ⟨hr.1, hr.2.1, hr.2.2.1⟩) hx
    · rw [hswapimg, hj.bijOn.image_eq, h.bijOn.image_eq]
  · -- the shared cells
    have h := isPiecewiseAffineBijOn_splitMap_of_superset he hK hc₁ hτ hle
    refine himg (dualCell_anti (by simp)) ?_
    rw [hswapimg, hj.bijOn.image_eq, h.bijOn.image_eq]

section Manifold

variable {q : E → Fin 3 → ℝ}
  (hq : IsPiecewiseAffineBijOn q (upperLink K c hc {v, w}).space (Metric.sphere 0 1))
include hc₁ hq

omit hvw in
/-- The part around is a manifold of one dimension less. -/
theorem exists_upManifold :
    ∃ P : SimplicialComplex ℝ E, P.IsCombinatorialManifoldWithBoundary 3 ∧
      P.space = chainSet (derived K c hc) c₁ (upChains K c {v, w}) := by
  obtain ⟨Q, hQ, -⟩ := exists_chart_upChains hK he hc₁ hq
  obtain ⟨P, hP, hPs⟩ := exists_complex_chainSet (finite_derived hK) hc₁ (upChains K c {v, w})
  obtain ⟨C, hC, hCs⟩ := exists_manifold_plBall 2
  exact ⟨P, isCombinatorialManifoldWithBoundary_of_bijOn hC hP (f := Q) (by rwa [hPs, hCs]), hPs⟩

omit hvw in
/-- The cell shared with the block of an end is the space of a complex with a simplex of full
dimension and none larger. -/
theorem exists_edgeLid {Γ : E × ℝ → E}
    (hΓ : IsPiecewiseAffineBijOn Γ
      (chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ Icc (0 : ℝ) 1)
      (dualCell (derived K c hc) c₁ {c {v, w}})) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ C : SimplicialComplex ℝ E, C.faces.Finite ∧
      C.space = Γ '' (chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ {t}) ∧
      (∀ s ∈ C.faces, s.card ≤ 4) ∧ ∃ s ∈ C.faces, s.card = 4 := by
  obtain ⟨P, hP, hPs⟩ := exists_upManifold hK he hc₁ hq
  let U := chainSet (derived K c hc) c₁ (upChains K c {v, w})
  have hsub : U ×ˢ ({t} : Set ℝ) ⊆ U ×ˢ Icc (0 : ℝ) 1 := prod_mono subset_rfl (singleton_subset_iff.2 ht)
  have hi : IsPiecewiseAffineBijOn (fun x : E ↦ (x, t)) P.space (U ×ˢ ({t} : Set ℝ)) := by
    rw [hPs]
    exact ⟨(isPiecewiseAffineOn_continuousAffineMap ((ContinuousAffineMap.id ℝ E).prod
      (ContinuousAffineMap.const ℝ E t)) _).congr fun _ _ ↦ rfl, fun x hx ↦ ⟨hx, rfl⟩,
      fun a _ b _ h ↦ congrArg Prod.fst h, fun z hz ↦ ⟨z.1, hz.1, Prod.ext rfl hz.2.symm⟩⟩
  have hg : IsPiecewiseAffineBijOn (Γ ∘ fun x : E ↦ (x, t)) P.space (Γ '' (U ×ˢ {t})) :=
    IsPiecewiseAffineBijOn.comp ⟨hΓ.isPiecewiseAffineOn.mono hsub,
      (hΓ.bijOn.injOn.mono hsub).bijOn_image⟩ hi
  obtain ⟨C, hC, hCs⟩ := GluingSpines.isCompactPolyhedron_image ⟨P, hP.1, rfl⟩
    hg.isPiecewiseAffineOn
  rw [hg.bijOn.image_eq] at hCs
  obtain ⟨g, hg', -⟩ := exists_symm_space hP.1 hg
  have hCm : C.IsCombinatorialManifoldWithBoundary 3 :=
    isCombinatorialManifoldWithBoundary_of_bijOn hP hC (f := g) (hCs.symm ▸ hg')
  refine ⟨C, hC, hCs, fun s hs ↦ card_le_of_isCombinatorialManifoldWithBoundary hCm hs, ?_⟩
  obtain ⟨x, hx⟩ : C.space.Nonempty := by
    rw [hCs]
    refine ⟨Γ (c {v, w}, t), mem_image_of_mem Γ ⟨?_, rfl⟩⟩
    exact mem_iUnion₂.2 ⟨{{c {v, w}}},
      ⟨⟨by simp [singleton_mem_derived (hc := hc).2 ⟨_, he, rfl⟩], by simp⟩,
        by simpa using singleton_mem_upChains hc he⟩,
      by simp [hc₁.apply_singleton (singleton_mem_derived (hc := hc).2 ⟨_, he, rfl⟩)]⟩
  obtain ⟨r, hr, -⟩ := mem_space_iff.1 hx
  obtain ⟨s, hs, -, hsc⟩ := exists_topFace hCm hr
  exact ⟨s, hs, hsc⟩

omit hvw in
/-- **The block is a connected manifold, and has a reflection.** -/
theorem exists_edgeReflection (hKc : ∀ s ∈ K.faces, s.card ≤ 5) (ω : K.Orientation 4)
    {Γ : E × ℝ → E}
    (hΓ : IsPiecewiseAffineBijOn Γ
      (chainSet (derived K c hc) c₁ (upChains K c {v, w}) ×ˢ Icc (0 : ℝ) 1)
      (dualCell (derived K c hc) c₁ {c {v, w}})) {ρ : E → E}
    (hρ : IsPiecewiseAffineBijOn ρ (upperLink K c hc {v, w}).space
      (upperLink K c hc {v, w}).space)
    (hρq : ∀ y ∈ (upperLink K c hc {v, w}).space,
      q (ρ y) = Function.update (q y) 2 (-(q y 2))) :
    ∃ (P : SimplicialComplex ℝ E) (R : E → E) (r : E → E),
      P.IsCombinatorialManifoldWithBoundary 4 ∧ IsConnected P.space ∧
      P.space = dualCell (derived K c hc) c₁ {c {v, w}} ∧
      IsPiecewiseAffineBijOn r (chainSet (derived K c hc) c₁ (upChains K c {v, w}))
        (chainSet (derived K c hc) c₁ (upChains K c {v, w})) ∧
      (∀ y ∈ chainSet (derived K c hc) c₁ (upChains K c {v, w} \ {{c {v, w}}}),
        eraseMap {v, w} hc₁ (r y) = ρ (eraseMap {v, w} hc₁ y)) ∧
      IsPiecewiseAffineBijOn R P.space P.space ∧
      (∀ u ∈ chainSet (derived K c hc) c₁ (upChains K c {v, w}), ∀ t ∈ Icc (0 : ℝ) 1,
        R (Γ (u, t)) = Γ (r u, t)) ∧
      HasSign ω ω R P.space (-1) := by
  classical
  set U := chainSet (derived K c hc) c₁ (upChains K c {v, w})
  obtain ⟨Q, hQ, hcone, hQval⟩ := exists_chart_upChains hK he hc₁ hq
  obtain ⟨PU, hPU, hPUs⟩ := exists_complex_chainSet (finite_derived hK) hc₁ (upChains K c {v, w})
  -- the reflection of the part around
  obtain ⟨kQ, hkQ, hkQinv⟩ := exists_symm_space hPU (hPUs.symm ▸ hQ)
  rw [hPUs] at hkQ hkQinv
  obtain ⟨r₃, hr₃, -, hr₃val⟩ := exists_cubeReflection 2
  have hr := hkQ.comp ((IsPiecewiseAffineBijOn.of_affine r₃ hr₃).comp hQ)
  have hQr : ∀ u ∈ U, Q ((kQ ∘ r₃ ∘ Q) u) = r₃ (Q u) := fun u hu ↦
    hkQinv.2 (hr₃.mapsTo (hQ.bijOn.mapsTo hu))
  -- the chart of the block
  let h4 : (ℝ × (Fin 3 → ℝ)) →ᴬ[ℝ] (Fin 4 → ℝ) :=
    (ContinuousLinearMap.pi fun i : Fin 4 ↦ Fin.cases
      ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ))
      (fun k : Fin 3 ↦ (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)))
      i).toContinuousAffineMap - ContinuousAffineMap.const ℝ _ (Fin.cons 1 0 : Fin 4 → ℝ)
  have h4val : ∀ z, h4 z = Fin.cons (2 * z.1 - 1) z.2 := fun z ↦ by
    ext i
    refine Fin.cases ?_ (fun k ↦ ?_) i <;> simp [h4]
  have h4bij : BijOn h4 (Icc (0 : ℝ) 1 ×ˢ plBall 3) (plBall 4) := by
    refine ⟨fun z hz i ↦ ?_, fun a _ b _ h ↦ ?_, fun x hx ↦ ?_⟩
    · rw [h4val]
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp only [Fin.cons_zero, abs_le]
        constructor <;> linarith [hz.1.1, hz.1.2]
      · simpa using hz.2 k
    · rw [h4val, h4val, Fin.cons_inj] at h
      exact Prod.ext (by linarith [h.1]) h.2
    · have h0 := abs_le.1 (hx 0)
      refine ⟨((x 0 + 1) / 2, fun k ↦ x k.succ), ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩,
        fun k ↦ hx k.succ⟩, ?_⟩
      rw [h4val]
      ext i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp; ring
      · simp
  have hswap : IsPiecewiseAffineBijOn (fun z : E × ℝ ↦ (z.2, Q z.1)) (U ×ˢ Icc (0 : ℝ) 1)
      (Icc (0 : ℝ) 1 ×ˢ plBall 3) := by
    refine ⟨(isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.snd ℝ E ℝ).toContinuousAffineMap _).prodMk
      (hQ.isPiecewiseAffineOn.comp (isPiecewiseAffineOn_continuousAffineMap
        (ContinuousLinearMap.fst ℝ E ℝ).toContinuousAffineMap _) fun z hz ↦ hz.1),
      fun z hz ↦ ⟨hz.2, hQ.bijOn.mapsTo hz.1⟩, fun a ha b hb h ↦ ?_, fun z hz ↦ ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      exact Prod.ext (hQ.bijOn.injOn ha.1 hb.1 h₂) h₁
    · obtain ⟨u, hu, hue⟩ := hQ.bijOn.surjOn hz.2
      exact ⟨(u, z.1), ⟨hu, hz.1⟩, Prod.ext rfl hue⟩
  obtain ⟨kΓ, hkΓ, hkΓinv⟩ := ((isConvexUnion_space hPU).prod_Icc 0 1).exists_inverse
    (t := dualCell (derived K c hc) c₁ {c {v, w}}) (φ := Γ) (by rw [hPUs]; exact hΓ)
  rw [hPUs] at hkΓ hkΓinv
  obtain ⟨P, hP, hPs⟩ := isCompactPolyhedron_dualCell (T := derived K c hc) (c := c₁)
    (s := {c {v, w}}) (finite_derived hK)
  have hchart : IsPiecewiseAffineBijOn (h4 ∘ (fun z : E × ℝ ↦ (z.2, Q z.1)) ∘ kΓ) P.space
      (plBall 4) := by
    rw [hPs]
    exact (IsPiecewiseAffineBijOn.of_affine h4 h4bij).comp (hswap.comp hkΓ)
  obtain ⟨C, hC, hCs⟩ := exists_manifold_plBall 3
  have hPm : P.IsCombinatorialManifoldWithBoundary 4 :=
    isCombinatorialManifoldWithBoundary_of_bijOn hC hP (hCs.symm ▸ hchart)
  have hconn : IsConnected P.space := by
    rw [hPs]
    have hp : ({c {v, w}} : Finset E) ∈ (derived K c hc).faces :=
      singleton_mem_derived.2 ⟨_, he, rfl⟩
    exact ((starConvex_dualCell (c := c₁) hp).isPathConnected
      (centre_mem_dualCell hp)).isConnected
  have hid : IsPiecewiseAffineBijOn (id : ℝ → ℝ) (Icc 0 1) (Icc 0 1) :=
    ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ ℝ) _, bijOn_id _⟩
  let R : E → E := Γ ∘ Prod.map (kQ ∘ r₃ ∘ Q) id ∘ kΓ
  have hR : IsPiecewiseAffineBijOn R P.space P.space := by
    rw [hPs]
    exact hΓ.comp ((IsPiecewiseAffineBijOn.prodMap' hr hid).comp hkΓ)
  obtain ⟨r₄, hr₄, hdet, hr₄val⟩ := exists_cubeReflection 3
  have hPK : P.space ⊆ K.space :=
    hPs ▸ (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.le
  refine ⟨P, R, kQ ∘ r₃ ∘ Q, hPm, hconn, hPs, hr, fun y hy ↦ ?_, hR, fun u hu t ht ↦ ?_,
    hasSign_neg_one_of_chart (m := 3) hK hKc ω hPm hconn hPK hchart hR hr₄ hdet fun x hx ↦ ?_⟩
  · have hE := isPiecewiseAffineBijOn_eraseMap_upRim he hK hc₁
    have hyU := chainSet_mono (T := derived K c hc) (c := c₁) sdiff_subset hy
    have hρy := hρ.bijOn.mapsTo (hE.bijOn.mapsTo hy)
    obtain ⟨y', hy', hye⟩ := hE.bijOn.surjOn hρy
    have hy'U := chainSet_mono (T := derived K c hc) (c := c₁) sdiff_subset hy'
    suffices (kQ ∘ r₃ ∘ Q) y = y' by rw [this, hye]
    refine hQ.bijOn.injOn (hr.bijOn.mapsTo hyU) hy'U ?_
    have h₁ := hQval y hy 1 (by simp)
    have h₂ := hQval y' hy' 1 (by simp)
    simp only [one_smul, add_sub_cancel] at h₁ h₂
    rw [hQr y hyU, h₁, h₂, hye, hρq _ (hE.bijOn.mapsTo hy)]
    ext k
    rw [hr₃val]
    rcases eq_or_ne k 2 with rfl | h <;> simp [*, Fin.last]
  · show Γ (Prod.map _ id (kΓ (Γ (u, t)))) = _
    rw [hkΓinv.1 (mk_mem_prod hu ht)]
    rfl
  · have hz := hkΓ.bijOn.mapsTo (hPs ▸ hx)
    show h4 ((fun z : E × ℝ ↦ (z.2, Q z.1)) (kΓ (Γ (Prod.map _ id (kΓ x))))) = _
    rw [hkΓinv.1 (⟨hr.bijOn.mapsTo hz.1, hz.2⟩ :
      Prod.map (kQ ∘ r₃ ∘ Q) id (kΓ x) ∈ U ×ˢ Icc (0 : ℝ) 1)]
    simp only [Prod.map_fst, Prod.map_snd, id_eq, Function.comp_apply]
    rw [show Q (kQ (r₃ (Q (kΓ x).1))) = r₃ (Q (kΓ x).1) from hQr _ hz.1, h4val, h4val]
    ext k
    rw [hr₄val]
    refine Fin.cases ?_ (fun i ↦ ?_) k
    · simp [Fin.last]
    · simp [hr₃val, Fin.ext_iff]

end Manifold

end HandleCalculus
