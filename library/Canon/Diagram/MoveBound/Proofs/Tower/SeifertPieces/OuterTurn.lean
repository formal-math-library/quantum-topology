/-
The fibre of the outer side when the cut of the outer piece of a split level is drilled out.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandCircle
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.BandFibre
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.InnerSide
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.SolidSplit
import Canon.Lemmas.LowDimensionalTopology.Tower.NaturalClasses
import Canon.Lemmas.LowDimensionalTopology.Tower.TurnExtension

/-!
# The fibre of the outer side

The outer piece of a split level is cut along a band to a solid torus, whose inner side is drilled
out of the level.  What is left is the solid torus of the split, the band and the lower half of the
collar of the cut piece.  The band and the two tori at its ends turn along the first circle; the
turn moves along the collar and continues over the solid torus of the split, so every point has a
loop that moves continuously with it.  Its class is a fibre that goes to the fibre of the level, and
at a point of the solid torus of the split it comes from that solid torus.

## Main results

* `LowDimensionalTopology.Tower.exists_imageTurn`: the turn of the image of a product of the circle.
* `LowDimensionalTopology.Tower.exists_solidTurn`: a turn of the frontier continued over a solid torus.
* `LowDimensionalTopology.Tower.IsSolidSplit.exists_rimTurn`: the turn of the band and the two tori.
* `LowDimensionalTopology.Tower.IsSolidSplit.exists_outerTurn`: the turn of what is left.
* `LowDimensionalTopology.Tower.IsSolidSplit.exists_isFibreClass_outer`: **the fibre**.

This file contains auxiliary lemmas only.
-/

open Set Real Topology
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath fundamentalGroupMulEquivOfPath)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A compact injective image of a product of the circle turns along the circle. -/
theorem exists_imageTurn {J E : Type*} [TopologicalSpace J] [Nonempty J] [TopologicalSpace E]
    [T2Space E] {S : Set J} (hS : IsCompact S) {f : Circle × J → E}
    (hf : ContinuousOn f (univ ×ˢ S)) (hi : InjOn f (univ ×ˢ S)) :
    ∃ R : E × I → E, ContinuousOn R ((f '' (univ ×ˢ S)) ×ˢ univ) ∧
      ∀ z, ∀ j ∈ S, ∀ s : I, R (f (z, j), s) = f (z * Circle.exp (2 * π * (s : ℝ)), j) := by
  obtain ⟨R, hR, hRf⟩ := exists_continuousOn_image (A := (Circle × J) × I)
    ((isCompact_univ.prod hS).prod isCompact_univ) (f := Prod.map f id)
    (hf.prodMap continuousOn_id) (fun p hp q hq h =>
      Prod.ext (hi hp.1 hq.1 (congrArg Prod.fst h :)) (congrArg Prod.snd h :))
    (φ := fun q => f (q.1.1 * Circle.exp (2 * π * (q.2 : ℝ)), q.1.2))
    (hf.comp (by fun_prop) fun q hq => ⟨mem_univ _, hq.1.2⟩)
  refine ⟨R, hR.mono ?_, fun z j hj s => hRf ((z, j), s) ⟨⟨mem_univ _, hj⟩, mem_univ _⟩⟩
  rintro ⟨x, s⟩ ⟨⟨q, hq, rfl⟩, -⟩
  exact ⟨(q, s), ⟨hq, mem_univ s⟩, rfl⟩

/-- A turn of the frontier of a solid torus continues over it. -/
theorem exists_solidTurn {E : Type*} [TopologicalSpace E] {V : Set E} (hV : IsClosed V)
    (e : V ≃ₜ Circle × Metric.closedBall (0 : ℂ) 1) (hconn : IsPreconnected (frontier V))
    {R : E × I → E} (hR : ContinuousOn R (frontier V ×ˢ univ))
    (hRV : ∀ x ∈ frontier V, ∀ s, R (x, s) ∈ frontier V)
    (h₀ : ∀ x ∈ frontier V, R (x, 0) = x) (h₁ : ∀ x ∈ frontier V, R (x, 1) = x) :
    ∃ f : E × I → E, ContinuousOn f (V ×ˢ univ) ∧
      (∀ x ∈ V, ∀ s, f (x, s) ∈ V ∧ f (x, 0) = x ∧ f (x, 1) = x) ∧
      EqOn f R (frontier V ×ˢ univ) := by
  classical
  let RV : V × I → V := fun q => if hq : R (q.1.1, q.2) ∈ V then ⟨_, hq⟩ else q.1
  have hval : ∀ v : V, (v : E) ∈ frontier V → ∀ s : I, (RV (v, s) : E) = R (v.1, s) :=
    fun v hv s => by simp only [RV, dif_pos (hV.frontier_subset (hRV _ hv s))]
  have hRVc : ContinuousOn RV ((Subtype.val ⁻¹' frontier V) ×ˢ univ) := by
    rw [IsInducing.subtypeVal.continuousOn_iff]
    exact (hR.comp (f := fun q : V × I => ((q.1 : E), q.2))
      (by fun_prop) fun q hq => ⟨hq.1, trivial⟩).congr fun q hq => hval q.1 hq.1 q.2
  have hVT : IsPreconnected (Subtype.val ⁻¹' frontier V : Set V) := by
    refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
    rwa [image_preimage_eq_of_subset (by simpa using hV.frontier_subset)]
  obtain ⟨F, hF₀, hF₁, hF⟩ := exists_turnExtension e
    (isClosed_frontier.preimage continuous_subtype_val) hVT hRVc
    (fun v hv => Subtype.ext ((hval v hv 0).trans (h₀ _ hv)))
    (fun v hv => Subtype.ext ((hval v hv 1).trans (h₁ _ hv)))
  refine ⟨fun q => if hq : q.1 ∈ V then F (⟨q.1, hq⟩, q.2) else q.1, ?_, fun x hx s => ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (F.continuous.comp
      (f := fun q : ↥(V ×ˢ (univ : Set I)) => ((⟨q.1.1, q.2.1⟩, q.1.2) : V × I))
      (by fun_prop))).congr fun q => ?_
    show (F (⟨q.1.1, q.2.1⟩, q.1.2) : E) =
      if hq : q.1.1 ∈ V then (F (⟨q.1.1, hq⟩, q.1.2) : E) else q.1.1
    rw [dif_pos q.2.1]
  · simp only [dif_pos hx, hF₀, hF₁, and_self, and_true]
    exact (F _).2
  · rintro ⟨x, s⟩ ⟨hx, -⟩
    have hxV := hV.frontier_subset hx
    simp only [dif_pos hxV, hF (show ((⟨x, hxV⟩ : V), s) ∈
      (Subtype.val ⁻¹' frontier V) ×ˢ (univ : Set I) from ⟨hx, trivial⟩)]
    exact hval _ hx s

variable {t B : ℕ} {X V C : Set (EuclideanSpace ℝ (Fin 3))} {h : ∀ x : X, FundamentalGroup X x}
  {hV : ∀ x : V, FundamentalGroup V x} {hC : ∀ x : C, FundamentalGroup C x}
  {β : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

namespace IsSolidSplit

/-- **The turn of the band and the two tori at its ends**, which keeps the frontier of the level,
that of the solid torus and that of the cut piece. -/
theorem exists_rimTurn (hs : IsSolidSplit B X h V C hV hC) (hconn : IsConnected (frontier X))
    (hb : IsSeifertBand C hC β) :
    ∃ R : EuclideanSpace ℝ (Fin 3) × I → EuclideanSpace ℝ (Fin 3),
      ContinuousOn R ((β '' seifertBandBox 1 ∪ frontier C) ×ˢ univ) ∧
      (∀ p ∈ seifertBandBox 1, ∀ s : I,
        R (β p, s) = β (p.1 * Circle.exp (2 * π * (s : ℝ)), p.2)) ∧
      (∀ x ∈ β '' seifertBandBox 1 ∪ frontier C, R (x, 0) = x ∧ R (x, 1) = x ∧
        InjOn (fun s : I => R (x, s)) {s | (s : ℝ) < 1}) ∧
      (∀ x ∈ frontier X, ∀ s, R (x, s) ∈ frontier X) ∧
      (∀ x ∈ frontier V, ∀ s, R (x, s) ∈ frontier V) ∧
      ∀ x ∈ frontier (seifertCut C β), ∀ s, R (x, s) ∈ frontier (seifertCut C β) := by
  classical
  have hCc := hs.level_right.polyhedron.isCompact
  have hVcl := hs.level_left.polyhedron.isClosed
  obtain ⟨eV⟩ := hs.solidTorus
  -- the two tori are the two frontiers
  have hVpre : IsPreconnected (frontier V) :=
    (hs.level_left.isConnected_frontier_of_solidTorus eV).isPreconnected
  have hAA : Disjoint (frontier X) (frontier V) := disjoint_left.2 fun x hx hxV =>
    hx.2 (hs.subset_interior (hVcl.frontier_subset hxV))
  have hcomp : ∀ {A A' : Set (EuclideanSpace ℝ (Fin 3))}, IsClosed A → IsClosed A' →
      Disjoint A A' → IsPreconnected A → frontier C = A ∪ A' →
      ∀ z ∈ A, connectedComponentIn (frontier C) z = A := by
    intro A A' hA hA' hd hAp he z hz
    refine Subset.antisymm (fun w hw => ?_)
      (hAp.subset_connectedComponentIn hz (he ▸ subset_union_left))
    refine (he.subset (connectedComponentIn_subset _ _ hw)).resolve_right fun hwA' => ?_
    obtain ⟨u, -, huA, huA'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
      A A' hA hA' ((connectedComponentIn_subset _ _).trans he.subset)
      ⟨z, mem_connectedComponentIn (he.superset (Or.inl hz)), hz⟩ ⟨w, hw, hwA'⟩
    exact disjoint_left.1 hd huA huA'
  set T₀ := connectedComponentIn (frontier C) (β (1, 0, 0))
  set T₁ := connectedComponentIn (frontier C) (β (1, 1, 0))
  have hmem : ∀ e : ℝ, e = 0 ∨ e = 1 →
      connectedComponentIn (frontier C) (β (1, e, 0)) = frontier X ∨
        connectedComponentIn (frontier C) (β (1, e, 0)) = frontier V := fun e he => by
    have hfr := (hb.mem_frontier_iff (1, e, 0) ⟨trivial, by rcases he with rfl | rfl <;> simp,
      by norm_num⟩).2 he
    rw [hs.frontier_right] at hfr
    exact hfr.imp (hcomp isClosed_frontier isClosed_frontier hAA hconn.isPreconnected
      hs.frontier_right _) (hcomp isClosed_frontier isClosed_frontier hAA.symm hVpre
        (hs.frontier_right.trans (union_comm _ _)) _)
  have hends : (T₀ = frontier X ∧ T₁ = frontier V) ∨ (T₀ = frontier V ∧ T₁ = frontier X) := by
    rcases hmem 0 (Or.inl rfl) with h₀ | h₀ <;> rcases hmem 1 (Or.inr rfl) with h₁ | h₁
    exacts [absurd (h₀.trans h₁.symm) hb.components_ne, Or.inl ⟨h₀, h₁⟩, Or.inr ⟨h₀, h₁⟩,
      absurd (h₀.trans h₁.symm) hb.components_ne]
  have hfrC : frontier C = T₀ ∪ T₁ := by
    rcases hends with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> rw [h₀, h₁, hs.frontier_right]
    exact union_comm _ _
  -- the three turns
  obtain ⟨τ₀, hτ₀c, hτ₀i, hτ₀r, hτ₀⟩ := hb.exists_chart 0 (Or.inl rfl)
  obtain ⟨τ₁, hτ₁c, hτ₁i, hτ₁r, hτ₁⟩ := hb.exists_chart 1 (Or.inr rfl)
  change range τ₀ = T₀ at hτ₀r
  change range τ₁ = T₁ at hτ₁r
  obtain ⟨Rb, hRb, hRbf⟩ := exists_imageTurn (S := Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
    (isCompact_Icc.prod isCompact_Icc) (hb.continuousOn.mono (seifertBandBox_mono one_le_two))
    (hb.injOn.mono (seifertBandBox_mono one_le_two))
  obtain ⟨R₀, hR₀, hR₀f⟩ := exists_imageTurn isCompact_univ hτ₀c.continuousOn hτ₀i.injOn
  obtain ⟨R₁, hR₁, hR₁f⟩ := exists_imageTurn isCompact_univ hτ₁c.continuousOn hτ₁i.injOn
  rw [univ_prod_univ, image_univ] at hR₀ hR₁
  let R : EuclideanSpace ℝ (Fin 3) × I → EuclideanSpace ℝ (Fin 3) := fun q =>
    if q.1 ∈ β '' seifertBandBox 1 then Rb q else if q.1 ∈ T₀ then R₀ q else R₁ q
  have hband : ∀ p ∈ seifertBandBox 1, ∀ s : I,
      R (β p, s) = β (p.1 * Circle.exp (2 * π * (s : ℝ)), p.2) := fun p hp s => by
    simp only [R, if_pos (mem_image_of_mem β hp)]
    exact hRbf p.1 p.2 hp.2 s
  have hd : Disjoint T₀ T₁ := disjoint_left.2 fun y hy hy' =>
    hb.components_ne ((connectedComponentIn_eq hy).trans (connectedComponentIn_eq hy').symm)
  -- on an end torus the turn is that of its chart
  have hchart : ∀ (e : ℝ), (e = 0 ∨ e = 1) →
      ∀ (τ : Circle × Circle → EuclideanSpace ℝ (Fin 3)), Function.Injective τ →
      range τ = connectedComponentIn (frontier C) (β (1, e, 0)) →
      (∀ z, ∀ s ∈ Icc (-2 : ℝ) 2, τ (z, Circle.exp (s * (π / 3))) = β (z, e, s)) →
      ∀ q : Circle × Circle, τ q ∈ β '' seifertBandBox 1 → ∀ s : I,
        R (τ q, s) = τ (q.1 * Circle.exp (2 * π * (s : ℝ)), q.2) := by
    intro e he τ hτi hτr hτ q hq s
    obtain ⟨⟨w, u, σ'⟩, hp, hpq⟩ := hq
    have hu : u = e := hb.eq_of_end_mem (seifertBandBox_mono one_le_two hp) he
      (hτr ▸ ⟨q, hpq.symm⟩)
    subst hu
    have hσ : σ' ∈ Icc (-2 : ℝ) 2 := (seifertBandBox_mono one_le_two hp).2.2
    rw [← hpq, hband _ hp s]
    obtain rfl := hτi ((hτ w σ' hσ).trans hpq)
    exact (hτ _ _ hσ).symm
  have hT₀ : ∀ (q : Circle × Circle) (s : I),
      R (τ₀ q, s) = τ₀ (q.1 * Circle.exp (2 * π * (s : ℝ)), q.2) := fun q s => by
    by_cases hq : τ₀ q ∈ β '' seifertBandBox 1
    · exact hchart 0 (Or.inl rfl) τ₀ hτ₀i hτ₀r hτ₀ q hq s
    · simp only [R, if_neg hq, if_pos (show τ₀ q ∈ T₀ from hτ₀r ▸ mem_range_self q)]
      exact hR₀f q.1 q.2 (mem_univ _) s
  have hT₁ : ∀ (q : Circle × Circle) (s : I),
      R (τ₁ q, s) = τ₁ (q.1 * Circle.exp (2 * π * (s : ℝ)), q.2) := fun q s => by
    by_cases hq : τ₁ q ∈ β '' seifertBandBox 1
    · exact hchart 1 (Or.inr rfl) τ₁ hτ₁i hτ₁r hτ₁ q hq s
    · simp only [R, if_neg hq, if_neg (show τ₁ q ∉ T₀ from fun h' =>
        disjoint_left.1 hd h' (hτ₁r ▸ mem_range_self q))]
      exact hR₁f q.1 q.2 (mem_univ _) s
  -- continuity on the three closed parts
  have hcont : ∀ {τ : Circle × Circle → EuclideanSpace ℝ (Fin 3)}
      {R' : EuclideanSpace ℝ (Fin 3) × I → EuclideanSpace ℝ (Fin 3)},
      ContinuousOn R' (range τ ×ˢ univ) →
      (∀ (q : Circle × Circle) (s : I),
        R (τ q, s) = τ (q.1 * Circle.exp (2 * π * (s : ℝ)), q.2)) →
      (∀ z, ∀ j ∈ (univ : Set Circle), ∀ s : I,
        R' (τ (z, j), s) = τ (z * Circle.exp (2 * π * (s : ℝ)), j)) →
      ContinuousOn R (range τ ×ˢ univ) := fun hR' hT hR'f => hR'.congr fun q hq => by
    obtain ⟨⟨p, hpq⟩, -⟩ := hq
    rw [← Prod.mk.eta (p := q), ← hpq, hT, ← hR'f p.1 p.2 (mem_univ _)]
  have hbc : IsClosed (β '' seifertBandBox 1) :=
    ((isCompact_seifertBandBox 1).image_of_continuousOn
      (hb.continuousOn.mono (seifertBandBox_mono one_le_two))).isClosed
  have hR : ContinuousOn R ((β '' seifertBandBox 1 ∪ frontier C) ×ˢ univ) := by
    rw [hfrC, ← hτ₀r, ← hτ₁r, union_prod, union_prod]
    refine (hRb.congr fun q hq => if_pos hq.1).union_of_isClosed
      ((hcont hR₀ hT₀ hR₀f).union_of_isClosed (hcont hR₁ hT₁ hR₁f) ?_ ?_) ?_ ?_
    · exact (isCompact_range hτ₀c).isClosed.prod isClosed_univ
    · exact (isCompact_range hτ₁c).isClosed.prod isClosed_univ
    · exact hbc.prod isClosed_univ
    · exact ((isCompact_range hτ₀c).isClosed.prod isClosed_univ).union
        ((isCompact_range hτ₁c).isClosed.prod isClosed_univ)
  -- each track is a circle
  have hloop : ∀ {J : Type} (f : Circle × J → EuclideanSpace ℝ (Fin 3)) (D : Set J),
      InjOn f (univ ×ˢ D) → ∀ z, ∀ j ∈ D, ∀ x, x = f (z, j) →
      (∀ s : I, R (x, s) = f (z * Circle.exp (2 * π * (s : ℝ)), j)) →
      R (x, 0) = x ∧ R (x, 1) = x ∧ InjOn (fun s : I => R (x, s)) {s | (s : ℝ) < 1} :=
    fun f D hf z j hj x hx hf' => by
      refine ⟨by rw [hf', hx]; simp, by rw [hf', hx]; simp, fun a ha b hb' hab => ?_⟩
      simp only [hf'] at hab
      exact eq_of_mul_exp_eq z ha hb' (congrArg Prod.fst (hf ⟨trivial, hj⟩ ⟨trivial, hj⟩ hab :))
  have hmoves : ∀ x ∈ frontier C, ∀ s, (x ∈ T₀ → R (x, s) ∈ T₀) ∧ (x ∈ T₁ → R (x, s) ∈ T₁) :=
    fun x _ s => ⟨fun hx => by
      obtain ⟨q, rfl⟩ := hτ₀r.symm.subset hx
      exact hT₀ q s ▸ hτ₀r ▸ mem_range_self _, fun hx => by
      obtain ⟨q, rfl⟩ := hτ₁r.symm.subset hx
      exact hT₁ q s ▸ hτ₁r ▸ mem_range_self _⟩
  have hX' : ∀ x ∈ frontier X, ∀ s, R (x, s) ∈ frontier X := fun x hx s => by
    have hm := hmoves x (hs.frontier_right.superset (Or.inl hx)) s
    rcases hends with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    exacts [h₀ ▸ hm.1 (h₀ ▸ hx), h₁ ▸ hm.2 (h₁ ▸ hx)]
  have hV' : ∀ x ∈ frontier V, ∀ s, R (x, s) ∈ frontier V := fun x hx s => by
    have hm := hmoves x (hs.frontier_right.superset (Or.inr hx)) s
    rcases hends with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    exacts [h₁ ▸ hm.2 (h₁ ▸ hx), h₀ ▸ hm.1 (h₀ ▸ hx)]
  refine ⟨R, hR, hband, fun x hx => ?_, hX', hV', fun x hx s => ?_⟩
  · rcases hx with ⟨p, hp, rfl⟩ | hx
    · exact hloop β _ (hb.injOn.mono (seifertBandBox_mono one_le_two)) p.1 p.2 hp.2 _ rfl
        (hband p hp)
    rcases hfrC.subset hx with hx | hx
    · obtain ⟨q, rfl⟩ := hτ₀r.symm.subset hx
      exact hloop τ₀ univ hτ₀i.injOn q.1 q.2 (mem_univ _) _ rfl (hT₀ q)
    · obtain ⟨q, rfl⟩ := hτ₁r.symm.subset hx
      exact hloop τ₁ univ hτ₁i.injOn q.1 q.2 (mem_univ _) _ rfl (hT₁ q)
  rw [hb.frontier_seifertCut hCc] at hx ⊢
  rcases hx with ⟨hxC, hxU⟩ | ⟨p, hp, rfl⟩
  swap
  · refine Or.inr ⟨(p.1 * Circle.exp (2 * π * (s : ℝ)), p.2), ⟨trivial, hp.2⟩, ?_⟩
    exact (hband p (side_mem_seifertBandBox le_rfl p.1 hp.2.1 hp.2.2) s).symm
  -- a track that meets the middle lies in it
  have hkeep : ∀ (e : ℝ), (e = 0 ∨ e = 1) →
      ∀ (τ : Circle × Circle → EuclideanSpace ℝ (Fin 3)), Function.Injective τ →
      range τ = connectedComponentIn (frontier C) (β (1, e, 0)) →
      (∀ z, ∀ s ∈ Icc (-2 : ℝ) 2, τ (z, Circle.exp (s * (π / 3))) = β (z, e, s)) →
      ∀ q q' : Circle × Circle, q'.2 = q.2 → τ q ∈ seifertCut C β → τ q' ∈ seifertCut C β := by
    intro e he τ hτi hτr hτ q q' hqq hq
    refine ⟨hCc.isClosed.frontier_subset (connectedComponentIn_subset _ _
      (hτr.subset (mem_range_self q'))), ?_⟩
    rintro ⟨⟨w, u, σ'⟩, hp, hpq⟩
    have hp1 : (w, u, σ') ∈ seifertBandBox 1 := ⟨trivial, hp.2.1, Ioo_subset_Icc_self hp.2.2⟩
    have hu : u = e := hb.eq_of_end_mem (seifertBandBox_mono one_le_two hp1) he
      (hτr ▸ ⟨q', hpq.symm⟩)
    subst hu
    have hσ : σ' ∈ Icc (-2 : ℝ) 2 := (seifertBandBox_mono one_le_two hp1).2.2
    have hq' := congrArg Prod.snd (hτi ((hτ w σ' hσ).trans hpq))
    refine hq.2 ⟨(q.1, u, σ'), ⟨trivial, hp.2⟩, ?_⟩
    rw [← hτ _ _ hσ]
    exact congrArg τ (Prod.ext rfl (hq'.trans hqq))
  refine Or.inl ⟨hfrC ▸ (hfrC.subset hxC).imp (hmoves x hxC s).1 (hmoves x hxC s).2, ?_⟩
  rcases hfrC.subset hxC with hx | hx
  · obtain ⟨q, rfl⟩ := hτ₀r.symm.subset hx
    exact hT₀ q s ▸ hkeep 0 (Or.inl rfl) τ₀ hτ₀i hτ₀r hτ₀ q _ rfl hxU
  · obtain ⟨q, rfl⟩ := hτ₁r.symm.subset hx
    exact hT₁ q s ▸ hkeep 1 (Or.inr rfl) τ₁ hτ₁i hτ₁r hτ₁ q _ rfl hxU

/-- The band and the frontier of the cut piece meet the cut in its frontier. -/
theorem seifertCut_inter_subset_frontier (hs : IsSolidSplit B X h V C hV hC)
    (hb : IsSeifertBand C hC β) :
    seifertCut C β ∩ (β '' seifertBandBox 1 ∪ frontier C) ⊆ frontier (seifertCut C β) := by
  rintro x ⟨hxU, hx⟩
  rw [hb.frontier_seifertCut hs.level_right.polyhedron.isCompact]
  exact hx.elim (fun hx => Or.inr (hb.inter_seifertCut.subset ⟨hxU, hx⟩))
    fun hx => Or.inl ⟨hx, hxU⟩

variable {c : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)}
  {ci : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) × ℝ} {τ : SolidTori 1}
  {φ : seifertCut C β ≃ₜ ↥(closure τ.openSet)}

/-- What is left when the inner side of the cut is drilled out of the level. -/
theorem drilled_eq_union (hs : IsSolidSplit B X h V C hV hC) (hb : IsSeifertBand C hC β)
    (hh : IsHalfCollar (seifertCut C β) c ci τ φ) :
    X \ τ.openSet = c '' (frontier (seifertCut C β) ×ˢ Icc (0 : ℝ) (1 / 2)) ∪
      β '' seifertBandBox 1 ∪ V := by
  set U := seifertCut C β
  have hUC : U ⊆ C := sdiff_subset
  have hoff : τ.openSet ⊆ U \ frontier U := fun y hy =>
    have hy' := hh.closure_subset (subset_closure hy)
    ⟨interior_subset hy', fun hyF => hyF.2 hy'⟩
  refine Subset.antisymm ?_ (union_subset (union_subset ?_ ?_) ?_)
  · rintro x ⟨hx, hxo⟩
    rcases hs.union_eq.superset hx with hxV | hxC
    · exact Or.inr hxV
    · exact Or.inl ((hb.union_seifertCut.superset hxC).imp_left
        fun hxU => hh.diff_openSet.subset ⟨hxU, hxo⟩)
  · intro x hx
    have := hh.diff_openSet.superset hx
    exact ⟨hs.subset_right (hUC this.1), this.2⟩
  · intro x hx
    exact ⟨hs.subset_right (hb.union_seifertCut.subset (Or.inr hx)),
      fun hxo => (hoff hxo).2 (hs.seifertCut_inter_subset_frontier hb ⟨(hoff hxo).1, Or.inl hx⟩)⟩
  · intro x hx
    refine ⟨hs.subset_left hx, fun hxo => (hoff hxo).2
      (hs.seifertCut_inter_subset_frontier hb ⟨(hoff hxo).1, Or.inr ?_⟩)⟩
    rw [hs.frontier_right]
    exact Or.inr (hs.inter_eq.subset ⟨hx, hUC (hoff hxo).1⟩)

/-- **The turn of what is left**: the turn of the band and the two tori at its ends moves along the
collar and continues over the solid torus of the split. -/
theorem exists_outerTurn (hs : IsSolidSplit B X h V C hV hC) (hconn : IsConnected (frontier X))
    (hb : IsSeifertBand C hC β) (hh : IsHalfCollar (seifertCut C β) c ci τ φ) :
    ∃ Λ : EuclideanSpace ℝ (Fin 3) × I → EuclideanSpace ℝ (Fin 3),
      ContinuousOn Λ ((X \ τ.openSet) ×ˢ univ) ∧
      (∀ x ∈ X \ τ.openSet, ∀ s, Λ (x, s) ∈ X \ τ.openSet ∧ Λ (x, 0) = x ∧ Λ (x, 1) = x) ∧
      (∀ x ∈ V, ∀ s, Λ (x, s) ∈ V) ∧
      (∀ p ∈ seifertBandBox 1, ∀ s : I,
        Λ (β p, s) = β (p.1 * Circle.exp (2 * π * (s : ℝ)), p.2)) ∧
      ∀ x ∈ frontier X ∪ frontier τ.openSet,
        (∀ s, Λ (x, s) ∈ frontier X ∪ frontier τ.openSet) ∧
        InjOn (fun s : I => Λ (x, s)) {s | (s : ℝ) < 1} := by
  classical
  obtain ⟨R, hR, hband, hRloop, hRX, hRV, hRF⟩ := hs.exists_rimTurn hconn hb
  have hrest := hs.drilled_eq_union hb hh
  have hcut := hs.seifertCut_inter_subset_frontier hb
  set U := seifertCut C β
  set band := β '' seifertBandBox 1
  set F := frontier U
  set half := c '' (F ×ˢ Icc (0 : ℝ) (1 / 2))
  have hCc := hs.level_right.polyhedron.isCompact
  have hUC : U ⊆ C := sdiff_subset
  have hUc : IsCompact U := hb.isCompact_seifertCut hCc
  have hbandC : band ⊆ C := fun x hx => hb.union_seifertCut.subset (Or.inr hx)
  have hF : F ⊆ band ∪ frontier C := fun x hx => by
    rw [show F = _ from hb.frontier_seifertCut hCc] at hx
    exact hx.elim (fun h' => Or.inr h'.1) fun h' => Or.inl (hb.inter_seifertCut.superset h').2
  have hrims : band ∪ frontier C ⊆ half ∪ band := union_subset subset_union_right fun x hx =>
    (hb.union_seifertCut.superset (hCc.isClosed.frontier_subset hx)).imp_left fun hxU =>
      ⟨(x, 0), ⟨hcut ⟨hxU, Or.inr hx⟩, le_rfl, by norm_num⟩, hh.zero x (hcut ⟨hxU, Or.inr hx⟩)⟩
  -- the turn over the solid torus of the split
  obtain ⟨eV⟩ := hs.solidTorus
  have hVcl := hs.level_left.polyhedron.isClosed
  have hrim : frontier V ⊆ band ∪ frontier C := fun x hx =>
    Or.inr (hs.frontier_right.superset (Or.inr hx))
  obtain ⟨fv, hfv, hfvV, hfvR⟩ := exists_solidTurn hVcl eV
    (hs.level_left.isConnected_frontier_of_solidTorus eV).isPreconnected
    (hR.mono (prod_mono hrim Subset.rfl)) hRV (fun x hx => (hRloop _ (hrim hx)).1)
    fun x hx => (hRloop _ (hrim hx)).2.1
  -- the three parts
  let Λ : EuclideanSpace ℝ (Fin 3) × I → EuclideanSpace ℝ (Fin 3) := fun q =>
    if q.1 ∈ half then c (R ((ci q.1).1, q.2), (ci q.1).2)
    else if q.1 ∈ band then R q else fv q
  have hhalfΛ : ∀ {y r} (s : I), y ∈ F → r ∈ Icc (0 : ℝ) (1 / 2) →
      Λ (c (y, r), s) = c (R (y, s), r) := fun {y r} s hy hr => by
    simp only [Λ, if_pos (show c (y, r) ∈ half from mem_image_of_mem c ⟨hy, hr⟩),
      hh.leftInv (show (y, r) ∈ F ×ˢ Icc (0 : ℝ) (1 / 2) from ⟨hy, hr⟩)]
  have hΛR : ∀ x ∈ band ∪ frontier C, ∀ s, Λ (x, s) = R (x, s) := fun x hx s => by
    by_cases hxh : x ∈ half
    · have hxF : x ∈ F := hcut ⟨(hh.diff_openSet.superset hxh).1, hx⟩
      conv_lhs => rw [← hh.zero x hxF, hhalfΛ s hxF (left_mem_Icc.2 (by norm_num))]
      exact hh.zero _ (hRF x hxF s)
    · simp only [Λ, if_neg hxh, if_pos ((hrims hx).resolve_left hxh)]
  have hΛV : EqOn Λ fv (V ×ˢ univ) := fun q hq => by
    obtain ⟨x, s⟩ := q
    by_cases hxr : x ∈ half ∪ band
    · have hxC : x ∈ C := hxr.elim (fun h' => hUC (hh.diff_openSet.superset h').1)
        fun h' => hbandC h'
      have hxf : x ∈ frontier V := hs.inter_eq.subset ⟨hq.1, hxC⟩
      exact (hΛR x (hrim hxf) s).trans (hfvR ⟨hxf, mem_univ s⟩).symm
    · simp only [Λ, if_neg fun h' => hxr (Or.inl h'), if_neg fun h' => hxr (Or.inr h')]
  have hΛV' : ∀ x ∈ V, ∀ s, Λ (x, s) ∈ V ∧ Λ (x, 0) = x ∧ Λ (x, 1) = x := fun x hx s => by
    rw [hΛV ⟨hx, mem_univ s⟩, hΛV ⟨hx, mem_univ 0⟩, hΛV ⟨hx, mem_univ 1⟩]
    exact hfvV x hx s
  have hFc : IsCompact F := hUc.of_isClosed_subset isClosed_frontier hUc.isClosed.frontier_subset
  have hhalfc : IsClosed half :=
    ((hFc.prod isCompact_Icc).image_of_continuousOn hh.continuousOn).isClosed
  have hbandc : IsClosed band := ((isCompact_seifertBandBox 1).image_of_continuousOn
    (hb.continuousOn.mono (seifertBandBox_mono one_le_two))).isClosed
  have hcimem : ∀ x ∈ half, (ci x).1 ∈ F ∧ (ci x).2 ∈ Icc (0 : ℝ) (1 / 2) := by
    rintro _ ⟨q, hq, rfl⟩
    rw [hh.leftInv hq]
    exact hq
  have hΛc : ContinuousOn Λ ((half ∪ band ∪ V) ×ˢ univ) := by
    rw [union_prod, union_prod]
    refine ((?_ : ContinuousOn Λ (half ×ˢ univ)).union_of_isClosed ?_
      (hhalfc.prod isClosed_univ) (hbandc.prod isClosed_univ)).union_of_isClosed
      (hfv.congr hΛV) ((hhalfc.prod isClosed_univ).union (hbandc.prod isClosed_univ))
      (hVcl.prod isClosed_univ)
    · have hcif : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 3) × I => ci q.1)
          (half ×ˢ univ) := hh.continuousOn_inv.comp continuousOn_fst fun q hq => hq.1
      refine (hh.continuousOn.comp (f := fun q : EuclideanSpace ℝ (Fin 3) × I =>
        (R ((ci q.1).1, q.2), (ci q.1).2)) ((hR.comp ((continuous_fst.comp_continuousOn hcif).prodMk
          continuousOn_snd) fun q hq => ⟨hF (hcimem _ hq.1).1, trivial⟩).prodMk
            (continuous_snd.comp_continuousOn hcif))
          fun q hq => ⟨hRF _ (hcimem _ hq.1).1 _, (hcimem _ hq.1).2⟩).congr
        fun q hq => if_pos hq.1
    · exact (hR.mono (prod_mono subset_union_left Subset.rfl)).congr
        fun q hq => hΛR q.1 (Or.inl hq.1) q.2
  refine ⟨Λ, hrest ▸ hΛc, fun x hx s => ?_, fun x hx s => (hΛV' x hx s).1,
    fun p hp s => (hΛR _ (Or.inl (mem_image_of_mem β hp)) s).trans (hband p hp s), ?_⟩
  · rw [hrest] at hx ⊢
    rcases hx with (hx | hx) | hx
    · obtain ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩ := hx
      rw [hhalfΛ s hy hr, hhalfΛ 0 hy hr, hhalfΛ 1 hy hr, (hRloop y (hF hy)).1,
        (hRloop y (hF hy)).2.1]
      exact ⟨Or.inl (Or.inl (mem_image_of_mem c ⟨hRF y hy s, hr⟩)), rfl, rfl⟩
    · rw [hΛR _ (Or.inl hx), hΛR _ (Or.inl hx), hΛR _ (Or.inl hx), (hRloop x (Or.inl hx)).1,
        (hRloop x (Or.inl hx)).2.1]
      obtain ⟨p, hp, rfl⟩ := hx
      rw [hband p hp]
      exact ⟨Or.inl (Or.inr (mem_image_of_mem β ⟨trivial, hp.2⟩)), rfl, rfl⟩
    · exact ⟨Or.inr (hΛV' x hx s).1, (hΛV' x hx s).2⟩
  rintro x (hx | hx)
  · have hxK : x ∈ band ∪ frontier C := Or.inr (hs.frontier_right.superset (Or.inl hx))
    simp only [hΛR x hxK]
    exact ⟨fun s => Or.inl (hRX x hx s), (hRloop x hxK).2.2⟩
  · obtain ⟨⟨z, r⟩, ⟨hz, hr⟩, rfl⟩ := hh.frontier_openSet.subset hx
    obtain rfl : r = 1 / 2 := hr
    have hI : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := right_mem_Icc.2 (by norm_num)
    simp only [hhalfΛ _ hz hI]
    refine ⟨fun s => Or.inr (hh.frontier_openSet.superset (mem_image_of_mem c ⟨hRF z hz s, rfl⟩)),
      fun a ha b hb' hab => (hRloop z (hF hz)).2.2 ha hb' ?_⟩
    exact congrArg Prod.fst ((hh.leftInv ⟨hRF z hz a, hI⟩).symm.trans
      ((congrArg ci hab).trans (hh.leftInv ⟨hRF z hz b, hI⟩)) :)

/-- **The fibre of the outer side.** -/
theorem exists_isFibreClass_outer (hs : IsSolidSplit B X h V C hV hC) (hX : IsSeifertLevel t X h)
    (hconn : IsConnected (frontier X)) (hb : IsSeifertBand C hC β)
    (hh : IsHalfCollar (seifertCut C β) c ci τ φ) :
    ∃ hC₂ : ∀ x : ↥(X \ τ.openSet), FundamentalGroup ↥(X \ τ.openSet) x,
      IsFibreClass (X \ τ.openSet) hC₂ ∧
      (∀ y, FundamentalGroup.map (⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩ :
        C(↥(X \ τ.openSet), X)) y (hC₂ y) = h (Set.inclusion sdiff_subset y)) ∧
      ∀ (hVY : V ⊆ X \ τ.openSet) (v : V), ∃ a, FundamentalGroup.map
        (⟨Set.inclusion hVY, continuous_inclusion hVY⟩ : C(V, ↥(X \ τ.openSet))) v a =
          hC₂ (Set.inclusion hVY v) := by
  obtain ⟨Λ, hΛc, hΛY, hΛV, hband, hΛfr⟩ := hs.exists_outerTurn hconn hb hh
  have hXc := hX.polyhedron.isClosed
  have hclX : closure τ.openSet ⊆ interior X :=
    hh.closure_subset.trans (interior_mono (sdiff_subset.trans hs.subset_right))
  have hp₀ : ((1 : Circle), (0 : ℝ), (0 : ℝ)) ∈ seifertBandBox 1 :=
    ⟨trivial, left_mem_Icc.2 zero_le_one, by norm_num⟩
  have hy₀Y : β (1, 0, 0) ∈ X \ τ.openSet :=
    (hs.drilled_eq_union hb hh).superset (Or.inl (Or.inr (mem_image_of_mem β hp₀)))
  set Y := X \ τ.openSet
  let G : Y × I → Y := fun q => ⟨Λ (q.1.1, q.2), (hΛY q.1 q.1.2 q.2).1⟩
  have hG : Continuous G := (hΛc.comp_continuous
    (f := fun q : Y × I => ((q.1.1 : EuclideanSpace ℝ (Fin 3)), q.2)) (by fun_prop)
    fun q => ⟨q.1.2, trivial⟩).subtype_mk _
  let ℓ : ∀ y : Y, Path y y := fun y => ⟨⟨fun s => G (y, s), by fun_prop⟩,
    Subtype.ext (hΛY y y.2 0).2.1, Subtype.ext (hΛY y y.2 1).2.2⟩
  let hC₂ : ∀ y : Y, FundamentalGroup Y y := fun y => fromPath (qmk (ℓ y))
  have hnat : ∀ (y z : Y) (p : Path y z),
      fundamentalGroupMulEquivOfPath p (hC₂ y) = hC₂ z := fun y z p => by
    have := mulEquivOfPath_loopFamily continuous_id ℓ hG p
    exact Path.map_id p ▸ this
  -- at the core of the band the class is that of the fibre
  set incl : C(Y, X) := ⟨Set.inclusion sdiff_subset, continuous_inclusion _⟩
  let y₀ : Y := ⟨β (1, 0, 0), hy₀Y⟩
  have hy₀ : FundamentalGroup.map incl y₀ (hC₂ y₀) = h (incl y₀) := by
    have hbC : β (1, 0, 0) ∈ C := hb.union_seifertCut.subset (Or.inr (mem_image_of_mem β hp₀))
    obtain ⟨l, hl, hlc⟩ := hb.core ⟨β (1, 0, 0), hbC⟩ rfl
    refine Eq.trans ?_ (hs.map_right hs.subset_right ⟨β (1, 0, 0), hbC⟩)
    rw [← hlc]
    show fromPath (qmk ((ℓ y₀).map incl.continuous)) =
      fromPath (qmk (l.map (continuous_inclusion hs.subset_right)))
    refine congrArg (fun p => fromPath (qmk p)) (Path.ext (funext fun s => Subtype.ext ?_))
    show Λ (β (1, 0, 0), s) = (l s : EuclideanSpace ℝ (Fin 3))
    rw [hband _ hp₀, hl, one_mul]
  have hman := isTopologicalManifold_drilled hX.isManifold hclX
  have : ConnectedSpace Y :=
    isConnected_iff_connectedSpace.1 (isConnected_drilled hXc hX.isConnected hclX)
  have := hman.pathConnectedSpace
  have hincl : ∀ y, FundamentalGroup.map incl y (hC₂ y) = h (incl y) := fun y => by
    let p : Path y₀ y := PathConnectedSpace.somePath _ _
    rw [← hnat _ _ p, FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hy₀]
    exact hX.isFibreClass.natural _ _ _
  refine ⟨hC₂, ⟨hnat, fun y hfin => hX.isFibreClass.infinite (incl y)
    (hincl y ▸ (FundamentalGroup.map incl y).isOfFinOrder hfin), fun y hy => ?_⟩, hincl,
    fun hVY v => ?_⟩
  · rw [frontier_drilled hXc hclX] at hy ⊢
    exact ⟨ℓ y, (hΛfr y hy).1,
      fun a ha b hb' hab => (hΛfr y hy).2 ha hb' (congrArg Subtype.val hab), rfl⟩
  -- over the solid torus of the split the loop lies in it
  let ℓV : Path v v := ⟨⟨fun s => ⟨Λ (v.1, s), hΛV v v.2 s⟩,
    (continuous_subtype_val.comp (hG.comp (f := fun s : I => (Set.inclusion hVY v, s))
      (by fun_prop))).subtype_mk _⟩,
    Subtype.ext (hΛY v (hVY v.2) 0).2.1, Subtype.ext (hΛY v (hVY v.2) 1).2.2⟩
  refine ⟨fromPath (qmk ℓV), ?_⟩
  show fromPath (qmk (ℓV.map (continuous_inclusion hVY))) = fromPath (qmk (ℓ _))
  exact congrArg (fun p => fromPath (qmk p)) (Path.ext rfl)

end IsSolidSplit

end LowDimensionalTopology.Tower

end
