/-
The twist move across a disc edge.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeCoords
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeLoop
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeTwists
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.MarkedSphere.PlaneTurns

/-!
# The twist move across a disc edge

Let an edge of a flat simple polyhedron in a four-manifold lie in two triangles of it only.  The
block of the edge has a bijection onto itself that keeps the orientation, fixes the polyhedron and
the meets with the blocks of the ends and carries the meets with the blocks of the two triangles
onto themselves.  On the first of these meets it keeps the coordinate inside the triangle and turns
the coordinate around it once.

The bijection is the twist of the block by a loop of the sphere around the edge, read along the
segment inside the edge.

## Main results

* `HandleCalculus.logChange_junction`: the turning of a loop read along a junction.
* `HandleCalculus.exists_edgeMove`: **the move.**
-/

noncomputable section

open Set Function Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.MarkedSphere
open Canon.GluingSpines (chainSet fullSet)
open scoped Real

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c}
  {X : Set E} {σ σ' : Finset E} {v w : E}

omit [DecidableEq E] in
/-- **The turning.**  If a map of the block of an edge keeps the level and moves the coordinate
around a triangle by a loop that turns a disc once, it turns every injective reading of that
coordinate once along the segment inside the edge. -/
theorem logChange_junction {J C : Set E} {Γ : E × ℝ → E} {St D : Set E} {pr : E → E × E}
    {er : E → E} (hSt : IsConvexUnion St)
    (hΓ : IsPiecewiseAffineBijOn Γ (St ×ˢ Icc (0 : ℝ) 1) J)
    (hpr : IsPiecewiseAffineBijOn pr J (C ×ˢ D)) (hJ : IsConvexUnion J) {ι : ℝ → E}
    (hval : ∀ u ∈ St, ∀ t ∈ Icc (0 : ℝ) 1, pr (Γ (u, t)) = (ι t, er u))
    (herD : er '' St = D)
    {H : E × ℝ → E} {T : (Fin 2 → ℝ) × ℝ → Fin 2 → ℝ} {j : (Fin 2 → ℝ) → E}
    (hj : IsPiecewiseAffineBijOn j (Metric.closedBall 0 (1 / 2)) D) (hT : IsFamily (plBall 2) T)
    (hTend : ∀ x ∈ plBall 2, T (x, 0) = x ∧ T (x, 1) = x)
    (hTnorm : ∀ x ∈ plBall 2, ∀ t ∈ Icc (0 : ℝ) 1, ‖T (x, t)‖ = ‖x‖)
    (hHT : ∀ x ∈ Metric.closedBall (0 : Fin 2 → ℝ) (1 / 2), ∀ t ∈ Icc (0 : ℝ) 1,
      H (j x, t) = j (T (x, t)))
    (hturn : ∀ x ∈ plBall 2, x ≠ 0 →
      Complex.logChange (fun t : unitInterval ↦ toComplex (T (x, (t : ℝ)))) = 2 * π * Complex.I)
    {R : E → E} (hR : ∀ u ∈ St, ∀ t ∈ Icc (0 : ℝ) 1,
      (pr (R (Γ (u, t)))).2 = H (er u, t))
    {γ : ℝ → E} (hγ : ContinuousOn γ (Icc 0 1)) (hγb : BijOn γ (Icc 0 1) C)
    {p : E} (hpD : p ∈ D) (hp : p ≠ j 0)
    {x : unitInterval → E} (hx : ∀ t, x t ∈ J ∧ pr (x t) = (γ t, p))
    {ν : E → ℂ} (hν : ContinuousOn ν D) (hνi : InjOn ν D) (hν0 : ν (j 0) = 0) :
    Complex.logChange (fun t ↦ ν (pr (R (x t))).2) = 2 * π * Complex.I ∨
      Complex.logChange (fun t ↦ ν (pr (R (x t))).2) = -(2 * π * Complex.I) := by
  obtain ⟨back, hback, hbinv⟩ := hJ.exists_inverse hpr
  obtain ⟨k, hk, hkinv⟩ := (hSt.prod_Icc 0 1).exists_inverse hΓ
  have hball : Metric.closedBall (0 : Fin 2 → ℝ) (1 / 2) ⊆ plBall 2 :=
    plBall_eq_closedBall 2 ▸ Metric.closedBall_subset_closedBall (by norm_num)
  have hfc : ContinuousOn (ν ∘ j) (Metric.closedBall 0 (1 / 2)) :=
    hν.comp hj.isPiecewiseAffineOn.1 hj.bijOn.mapsTo
  have hfi : InjOn (ν ∘ j) (Metric.closedBall 0 (1 / 2)) :=
    hνi.comp hj.bijOn.injOn hj.bijOn.mapsTo
  obtain ⟨z, hz, rfl⟩ := hj.bijOn.surjOn hpD
  have hz0 : z ≠ 0 := fun h ↦ hp (by rw [h])
  have hmem : ∀ a : unitInterval, T (z, (a : ℝ)) ∈ Metric.closedBall 0 (1 / 2) := fun a ↦ by
    rw [mem_closedBall_zero_iff, hTnorm z (hball hz) a a.2, ← mem_closedBall_zero_iff]
    exact hz
  set G : unitInterval → ℂ := fun a ↦ ν (j (T (z, (a : ℝ))))
  have hTc : Continuous fun a : unitInterval ↦ T (z, (a : ℝ)) :=
    hT.isPiecewiseAffineOn.1.comp_continuous (by fun_prop) fun a ↦ mk_mem_prod (hball hz) a.2
  have hTne : ∀ a : unitInterval, T (z, (a : ℝ)) ≠ 0 := fun a h ↦ hz0 (norm_eq_zero.1 (by
    rw [← hTnorm z (hball hz) a a.2, h, norm_zero]))
  have hG0 : ∀ a, G a ≠ 0 := fun a h ↦
    hTne a (hfi (hmem a) (Metric.mem_closedBall_self (by norm_num)) (h.trans hν0.symm))
  have hGturn := logChange_comp_injective (by norm_num) hfc hfi hν0 hTc
    (fun a ↦ mem_closedBall_zero_iff.1 (hmem a)) hTne
    (by simp only [Set.Icc.coe_zero, Set.Icc.coe_one, (hTend z (hball hz)).1,
      (hTend z (hball hz)).2])
  rw [hturn z (hball hz) hz0] at hGturn
  -- the level
  have hlev : ∀ t, (k (x t)).1 ∈ St ∧ (k (x t)).2 ∈ Icc (0 : ℝ) 1 ∧
      er (k (x t)).1 = j z ∧ ι (k (x t)).2 = γ t ∧ Γ (k (x t)) = x t := fun t ↦ by
    have hm := hk.bijOn.mapsTo (hx t).1
    have he : Γ (k (x t)) = x t := hkinv.2 (hx t).1
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj ((hval _ hm.1 _ hm.2).symm.trans
      ((congrArg pr he).trans (hx t).2))
    exact ⟨hm.1, hm.2, h₂, h₁, he⟩
  have hxc : Continuous x := by
    rw [show x = fun t : unitInterval ↦ back (γ t, j z) from funext fun t ↦ by
      rw [← (hx t).2, hbinv.1 (hx t).1]]
    exact hback.isPiecewiseAffineOn.1.comp_continuous
      ((hγ.comp_continuous continuous_subtype_val fun t ↦ t.2).prodMk continuous_const)
      fun t ↦ ⟨hγb.mapsTo t.2, hpD⟩
  set u : unitInterval → unitInterval := fun t ↦ ⟨(k (x t)).2, (hlev t).2.1⟩
  have huc : Continuous u := Continuous.subtype_mk (continuous_snd.comp
    (hk.isPiecewiseAffineOn.1.comp_continuous hxc fun t ↦ (hx t).1)) _
  have hub : Function.Bijective u := by
    refine ⟨fun t t' h ↦ Subtype.ext (hγb.injOn t.2 t'.2 ?_), fun a ↦ ?_⟩
    · rw [← (hlev t).2.2.2.1, ← (hlev t').2.2.2.1]
      exact congrArg ι (congrArg Subtype.val h)
    · obtain ⟨u₀, hu₀, hu₀z⟩ := herD.superset hpD
      have hy := hΓ.bijOn.mapsTo (mk_mem_prod hu₀ a.2)
      have hya := hval u₀ hu₀ a a.2
      obtain ⟨t, ht, hta⟩ := hγb.surjOn (hya ▸ hpr.bijOn.mapsTo hy).1
      refine ⟨⟨t, ht⟩, Subtype.ext ?_⟩
      have hxy : x ⟨t, ht⟩ = Γ (u₀, a) := hpr.bijOn.injOn (hx _).1 hy (by
        rw [(hx _).2, hya, hu₀z]
        exact Prod.ext hta rfl)
      simp only [u, hxy, hkinv.1 (mk_mem_prod hu₀ a.2)]
  have hcomp : (fun t ↦ ν (pr (R (x t))).2) = G ∘ u := funext fun t ↦ by
    obtain ⟨h₁, h₂, h₃, -, h₅⟩ := hlev t
    simp only [Function.comp_apply, G, u]
    rw [show R (x t) = R (Γ (k (x t))) by rw [h₅], hR _ h₁ _ h₂, h₃, hHT z hz _ h₂]
  have hGc : Continuous G := hfc.comp_continuous hTc hmem
  rw [hcomp]
  rcases logChange_comp_bijective hGc hG0 huc hub with h | h <;>
    rw [h] <;> rcases hGturn with h' | h' <;>
    rw [show Complex.logChange G = _ from h'] <;> simp

/-- **The twist move across a disc edge.** -/
theorem exists_edgeMove (hK : K.IsCombinatorialManifoldWithBoundary 4) (ω : K.Orientation 4)
    (hX : IsFlatSimpleSubpolyhedron X K.space) (hfull : fullSet K X = X)
    (hc₁ : IsCentreMap (derived K c hc) c₁)
    (hσ : σ ∈ K.faces) (hσc : σ.card = 3) (hσX : (σ : Set E) ⊆ X)
    (hσ' : σ' ∈ K.faces) (hσ'c : σ'.card = 3) (hσ'X : (σ' : Set E) ⊆ X) (hne : σ ≠ σ')
    (hvw : v ≠ w) (heσ : {v, w} ⊆ σ) (heσ' : {v, w} ⊆ σ')
    (honly : ∀ τ ∈ K.faces, τ.card = 3 → {v, w} ⊆ τ → (τ : Set E) ⊆ X → τ = σ ∨ τ = σ') :
    ∃ R : E → E, IsPiecewiseAffineBijOn R (dualCell (derived K c hc) c₁ {c {v, w}})
        (dualCell (derived K c hc) c₁ {c {v, w}}) ∧
      HasSign ω ω R (dualCell (derived K c hc) c₁ {c {v, w}}) 1 ∧
      EqOn R id (X ∩ dualCell (derived K c hc) c₁ {c {v, w}}) ∧
      EqOn R id (dualCell (derived K c hc) c₁ {v, c {v, w}}) ∧
      EqOn R id (dualCell (derived K c hc) c₁ {w, c {v, w}}) ∧
      R '' dualCell (derived K c hc) c₁ {c {v, w}, c σ} =
        dualCell (derived K c hc) c₁ {c {v, w}, c σ} ∧
      R '' dualCell (derived K c hc) c₁ {c {v, w}, c σ'} =
        dualCell (derived K c hc) c₁ {c {v, w}, c σ'} ∧
      (∀ x ∈ dualCell (derived K c hc) c₁ {c {v, w}, c σ},
        (splitMap σ hc₁ (R x)).1 = (splitMap σ hc₁ x).1) ∧
      ∀ γ : ℝ → E, ContinuousOn γ (Icc 0 1) →
        BijOn γ (Icc 0 1)
          (chainSet (derived K c hc) c₁ {a ∈ lowChains K c σ | c {v, w} ∈ a}) →
      ∀ p ∈ chainSet (derived K c hc) c₁ (upChains K c σ), p ≠ c σ →
      ∀ x : unitInterval → E, (∀ t, x t ∈ dualCell (derived K c hc) c₁ {c {v, w}, c σ} ∧
        splitMap σ hc₁ (x t) = (γ t, p)) →
      ∀ ν : E → ℂ, ContinuousOn ν (chainSet (derived K c hc) c₁ (upChains K c σ)) →
        InjOn ν (chainSet (derived K c hc) c₁ (upChains K c σ)) → ν (c σ) = 0 →
        Complex.logChange (fun t ↦ ν (splitMap σ hc₁ (R (x t))).2) = 2 * π * Complex.I ∨
        Complex.logChange (fun t ↦ ν (splitMap σ hc₁ (R (x t))).2) = -(2 * π * Complex.I) := by
  classical
  set e : Finset E := {v, w} with hedef
  have hec : e.card = 2 := Finset.card_pair hvw
  have he : e ∈ K.faces := K.down_closed hσ heσ (Finset.insert_nonempty _ _)
  have heX : (e : Set E) ⊆ X := (Finset.coe_subset.2 heσ).trans hσX
  have hlt : ∀ τ : Finset E, τ.card = 3 → e ⊆ τ → e ⊂ τ := fun τ hτ h ↦
    h.ssubset_of_ne fun h' ↦ by rw [h', hτ] at hec; omega
  have hKc : ∀ s ∈ K.faces, s.card ≤ 5 := fun s hs ↦
    card_le_of_isCombinatorialManifoldWithBoundary (m := 3) hK hs
  have hσe := hlt σ hσc heσ
  have hσ'e := hlt σ' hσ'c heσ'
  -- the loop of the sphere around the edge
  obtain ⟨⟨q, hq⟩, -⟩ := exists_upperLink_triangles (hc := hc) hK.1 hX hfull hvw he heX
  set L := upperLink K c hc e
  obtain ⟨ψ, hψ, -⟩ := exists_symm_space (finite_upperLink hK.1) hq
  obtain ⟨H, T, j, hH, hHend, hHt, hj, hjD, hj0, hT, hTend, hTnorm, hHT, hTturn⟩ :=
    exists_star_loop (finite_upperLink hK.1) (by rwa [← plSphere_eq_sphere] at hψ)
      (isCentreMap_upperLink hc₁) (singleton_mem_upperLink (hc := hc) hσ hσe)
      (singleton_mem_upperLink (hc := hc) hσ' hσ'e)
      fun h ↦ hne (hc.injOn hσ hσ' (eq_of_pair_mem_upperLink hσ hσ' (hσc.trans hσ'c.symm) h))
  have htri : ∀ τ ∈ K.faces, e ⊂ τ → (τ : Set E) ⊆ X → τ = σ ∨ τ = σ' := fun τ hτ heτ hτX ↦ by
    refine honly τ hτ ?_ heτ.subset hτX
    have := card_le_three_of_subset hfull hX.1 hτ hτX
    have := Finset.card_lt_card heτ
    omega
  have hkeep : ∀ τ, τ = σ ∨ τ = σ' → ∀ t ∈ Icc (0 : ℝ) 1, H (c τ, t) = c τ ∧
      (fun y ↦ H (y, t)) '' dualCell L c₁ {c τ} = dualCell L c₁ {c τ} := by
    rintro τ (rfl | rfl) t ht
    exacts [⟨(hHt t ht).1, (hHt t ht).2.2.1⟩, ⟨(hHt t ht).2.1, (hHt t ht).2.2.2⟩]
  -- the twist of the block
  obtain ⟨l, Γ, -, -, -, hΓ, hval, hlid0, hlid1, hbase, hcells⟩ :=
    exists_edgeProduct hK.1 hvw he hc₁
  set U := chainSet (derived K c hc) c₁ (upChains K c e)
  obtain ⟨g, hg, hgX, hg0, hg1, hgcells, hgside⟩ := exists_edgeTwist hK.1 hfull hX.1 hc₁ hvw he
    heX hq hΓ hval hbase hcells
    (χ := id) ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _, bijOn_id _⟩
    (fun _ _ _ ↦ rfl) (ψ := id) hH
    (fun y hy ↦ ⟨Prod.ext (hHend y hy).1 rfl, Prod.ext (hHend y hy).2 rfl⟩)
    (fun _ _ ↦ rfl)
    (fun τ hτ h₁ h₂ t ht ↦ Prod.ext (hkeep τ (htri τ hτ h₁ h₂) t ht).1 rfl)
    (fun τ hτ h₁ h₂ ↦ by
      have hk := hkeep τ (htri τ hτ h₁ h₂)
      refine Subset.antisymm ?_ fun ⟨y, t⟩ hyt ↦ ?_
      · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
        exact ⟨(hk t ht).2.subset (mem_image_of_mem _ hy), ht⟩
      · obtain ⟨s, hs, hsy⟩ := (hk t hyt.2).2.superset hyt.1
        exact ⟨(s, t), ⟨hs, hyt.2⟩, Prod.ext hsy rfl⟩)
  have hg0' : EqOn g id (dualCell (derived K c hc) c₁ {v, c e}) := by
    rw [← hlid0]
    rintro _ ⟨⟨u, t⟩, ⟨hu, rfl⟩, rfl⟩
    exact hg0 u hu
  have hg1' : EqOn g id (dualCell (derived K c hc) c₁ {w, c e}) := by
    rw [← hlid1]
    rintro _ ⟨⟨u, t⟩, ⟨hu, rfl⟩, rfl⟩
    exact hg1 u hu
  have hsign : HasSign ω ω g (dualCell (derived K c hc) c₁ {c e}) 1 := by
    have hvX : v ∈ X := heX (by simp [hedef])
    obtain ⟨A', hA', hA's⟩ :=
      exists_vertexManifold hK.1 hX hfull hc₁ (singleton_mem_of_pair he).1 hvX
    obtain ⟨C, hC, hCs, hCc, hCtop⟩ := exists_edgeLid hK.1 he hc₁ hq hΓ (t := 0) (by simp)
    obtain ⟨q₁, ρ, hq₁, hρ, -, hρq⟩ := exists_reflection_points (P := (∅ : Set E))
      (finite_upperLink hK.1) hq (empty_subset _) finite_empty (by simp)
    obtain ⟨A, -, -, hA, hconn, hAs, -⟩ :=
      exists_edgeReflection hK.1 he hc₁ hq₁ hKc ω hΓ hρ hρq
    have hDK : ∀ s, dualCell (derived K c hc) c₁ s ⊆ K.space := fun s ↦
      (dualCell_subset_space hc₁).trans (isSubdivision_derived hc).space_eq.le
    rw [← hAs] at hg ⊢
    obtain ⟨ε, hε, hs, -⟩ :=
      exists_hasSign (m := 3) hK.1 hK.1 hKc hKc ω ω hA hconn (hAs ▸ hDK _) hA.1 (hAs ▸ hDK _) hg
    obtain rfl := HasSign.eq_one_of_fixed (m := 3) hK.1 hKc hA hA' hC hCc hCtop
      (by rw [hAs, hA's, hCs, hlid0, dualCell_inter hc₁, ← Finset.insert_eq, Finset.pair_comm])
      (hAs ▸ hDK _) (hA's ▸ hDK _) hg (by rw [hCs, hlid0]; exact hg0') hε hs
    exact hs
  -- the coordinates around the first triangle
  set J := dualCell (derived K c hc) c₁ {c e, c σ}
  set St := chainSet (derived K c hc) c₁ {b ∈ upChains K c e | c σ ∈ b}
  obtain ⟨ι, hι⟩ := exists_junction_coords hc₁ he hσ heσ hec hσc
  have hStU : St ⊆ chainSet (derived K c hc) c₁ (upChains K c e \ {{c e}}) :=
    chainSet_mono fun b hb ↦ ⟨hb.1, fun h ↦ hσe.ne (hc.injOn hσ he
      (Finset.mem_singleton.1 (mem_singleton_iff.1 h ▸ hb.2))).symm⟩
  have hStU' : St ⊆ U := chainSet_mono (sep_subset _ _)
  have hcell := hcells σ hσ heσ
  have hΓJ : IsPiecewiseAffineBijOn Γ (St ×ˢ Icc (0 : ℝ) 1) J :=
    ⟨hΓ.isPiecewiseAffineOn.mono (prod_mono hStU' subset_rfl),
      by rw [show J = _ from hcell.symm]
         exact (hΓ.bijOn.injOn.mono (prod_mono hStU' subset_rfl)).bijOn_image⟩
  have hσval : ∀ u ∈ St, ∀ t ∈ Icc (0 : ℝ) 1,
      splitMap σ hc₁ (Γ (u, t)) = (ι (l t), eraseMap e hc₁ u) := fun u hu t ht ↦ by
    rw [hι _ (hΓJ.bijOn.mapsTo (mk_mem_prod hu ht)), hval u (hStU' hu) t ht]
  have hgval : ∀ u ∈ St, ∀ t ∈ Icc (0 : ℝ) 1,
      splitMap σ hc₁ (g (Γ (u, t))) = (ι (l t), H (eraseMap e hc₁ u, t)) := fun u hu t ht ↦ by
    obtain ⟨⟨u', t'⟩, hu', hgu, heq⟩ := hgside u (hStU hu) t ht
    obtain ⟨h₁, rfl⟩ : eraseMap e hc₁ u' = H (eraseMap e hc₁ u, t) ∧ t' = t := Prod.mk.inj heq
    have hmem : g (Γ (u, t')) ∈ J := by
      refine (hgcells σ hσ hσe hσX).subset (mem_image_of_mem g ?_)
      exact hΓJ.bijOn.mapsTo (mk_mem_prod hu ht)
    rw [hι _ hmem, hgu, hval u' (chainSet_mono sdiff_subset hu'.1) t' ht, h₁]
  refine ⟨g, hg, hsign, hgX, hg0', hg1', hgcells σ hσ hσe hσX, hgcells σ' hσ' hσ'e hσ'X,
    fun x hx ↦ ?_, fun γ hγ hγb p hpW hp x hx ν hν hνi hν0 ↦ ?_⟩
  · obtain ⟨⟨u, t⟩, hut, rfl⟩ := hΓJ.bijOn.surjOn hx
    rw [hgval u hut.1 t hut.2, hσval u hut.1 t hut.2]
  have hpr : IsPiecewiseAffineBijOn (splitMap σ hc₁) J
      (chainSet (derived K c hc) c₁ {a ∈ lowChains K c σ | c e ∈ a} ×ˢ
        chainSet (derived K c hc) c₁ (upChains K c σ)) := by
    rw [show J = dualCell (derived K c hc) c₁ {c σ, c e} by
      simp only [J, Finset.pair_comm (c e) (c σ)]]
    exact isPiecewiseAffineBijOn_splitMap_of_subset hσ hK.1 hc₁ he heσ
  have herD : eraseMap e hc₁ '' St = chainSet (derived K c hc) c₁ (upChains K c σ) := by
    refine Subset.antisymm ?_ fun y hy ↦ ?_
    · rintro _ ⟨u, hu, rfl⟩
      have h := hpr.bijOn.mapsTo (hΓJ.bijOn.mapsTo (mk_mem_prod hu (left_mem_Icc.2 zero_le_one)))
      rw [hσval u hu 0 (by simp)] at h
      exact h.2
    · obtain ⟨b, hb⟩ := hpr.bijOn.surjOn (mk_mem_prod (hγb.mapsTo (left_mem_Icc.2 zero_le_one)) hy)
      obtain ⟨⟨u, t⟩, hut, rfl⟩ := hΓJ.bijOn.surjOn hb.1
      rw [hσval u hut.1 t hut.2] at hb
      exact ⟨u, hut.1, congrArg Prod.snd hb.2⟩
  have hball : Metric.closedBall (0 : Fin 2 → ℝ) (1 / 2) ⊆ plBall 2 :=
    plBall_eq_closedBall 2 ▸ Metric.closedBall_subset_closedBall (by norm_num)
  have hjb : IsPiecewiseAffineBijOn j (Metric.closedBall 0 (1 / 2))
      (chainSet (derived K c hc) c₁ (upChains K c σ)) :=
    ⟨hj.isPiecewiseAffineOn.mono hball, by
      rw [← herD, image_eraseMap_upStar hK.1 he hc₁ hσ hσe, ← hjD]
      exact (hj.bijOn.injOn.mono hball).bijOn_image⟩
  have hconv : ∀ S, IsConvexUnion (chainSet (derived K c hc) c₁ S) := fun S ↦ by
    obtain ⟨P, hP, hPs⟩ := exists_complex_chainSet (finite_derived hK.1) hc₁ S
    exact hPs ▸ isConvexUnion_space hP
  exact logChange_junction (hconv _) hΓJ hpr
    (by rw [show J = _ from dualCell_eq_chainSet]; exact hconv _) hσval herD hjb
    hT hTend hTnorm hHT hTturn (fun u hu t ht ↦ by rw [hgval u hu t ht]) hγ hγb hpW (hj0 ▸ hp) hx
    hν hνi (hj0 ▸ hν0)

end HandleCalculus
