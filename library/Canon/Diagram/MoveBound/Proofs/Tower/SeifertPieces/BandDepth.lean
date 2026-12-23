/-
The depth falls when a level is cut along a band.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.GeometricClosure
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Band
import Canon.Lemmas.Topology.NotHomeomorph
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.ChamberFibre
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageCut

/-!
# The depth falls along a band

An irreducible piece of space bounded by more than one torus is no solid torus, so it is a stage
for chains of cuts.  The map to the circle that runs once across the band has no lift on the torus
at an end of it and is constant on the cut piece, so either the cut piece has one torus or its
depth is less.

## Main results

* `LowDimensionalTopology.Tower.isToralPiece_of_not_isConnected_frontier`
* `LowDimensionalTopology.Tower.isCutStage_preimage`: a toral piece injective in the space is a stage.
* `LowDimensionalTopology.Tower.IsSeifertBand.exists_depth_seifertCut`

This file contains auxiliary lemmas only.
-/

open Set Real Topology TopManifold
open NormalSurfaces.TorusUniqueness (IsToralPiece)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {X A : Set (EuclideanSpace ℝ (Fin 3))}

/-- **An irreducible piece of space with tori as frontier, at least two of them, is a toral
piece**: it is no solid torus, the boundary of which is connected. -/
theorem isToralPiece_of_not_isConnected_frontier (hc : IsCompact X) (hconn : IsConnected X)
    (hirr : Manifold3.IsIrreducible X) (hman : IsTopologicalManifold 3 X)
    (htor : ∀ x ∈ frontier X, Nonempty (connectedComponentIn (frontier X) x ≃ₜ Circle × Circle))
    (hne : ¬ IsConnected (frontier X)) : IsToralPiece X := by
  have : CompactSpace X := isCompact_iff_compactSpace.1 hc
  have : ConnectedSpace X := isConnected_iff_connectedSpace.1 hconn
  have hbd : Subtype.val '' Canon.manifoldBoundary 3 X = frontier X :=
    Canon.image_manifoldBoundary_eq_frontier (n := 3) finrank_euclideanSpace_fin hc.isClosed
  have hfne : (frontier X).Nonempty :=
    nonempty_frontier_iff.2 ⟨hconn.nonempty, fun h => noncompact_univ _ (h ▸ hc)⟩
  refine ((Chambers.isToralPiece_or_solidTorus (isOrientableManifold_of_isClosed hc.isClosed hman)
    (hirr.toOther hman) (by rw [← hbd] at hfne; exact hfne.of_image) fun y hy => ?_).resolve_right
      ?_)
  · obtain ⟨τ⟩ := htor y (hbd.subset (mem_image_of_mem _ hy))
    refine ⟨(IsEmbedding.subtypeVal.homeomorphImage _).trans
      ((Homeomorph.setCongr ?_).trans τ)⟩
    rw [Manifold3.image_connectedComponentIn_of_isEmbedding IsEmbedding.subtypeVal hy, hbd]
  · rintro ⟨e⟩
    refine hne ?_
    rw [← hbd, ← Canon.image_manifoldBoundary (n := 3) e.symm,
      show Canon.manifoldBoundary 3 Canon.SolidTorus = range Canon.SolidTorus.boundaryMap from ?_]
    · exact ((isConnected_range Canon.SolidTorus.continuous_boundaryMap).image _
        e.symm.continuous.continuousOn).image _ continuous_subtype_val.continuousOn
    ext q
    rw [Canon.mem_manifoldBoundary_solidTorus_iff]
    exact ⟨fun hq => ⟨(q.1, ⟨q.2, mem_sphere_zero_iff_norm.2 hq⟩), rfl⟩,
      fun ⟨v, hv⟩ => hv ▸ v.2.norm_coe⟩

/-- A toral piece in a piece of space into which the discs retreat is a stage. -/
theorem isCutStage_preimage (hAX : A ⊆ X) (hman : IsTopologicalManifold 3 A)
    (hA : IsToralPiece A)
    (hr : Canon.Chartwise.DiscsRetreat univ (Subtype.val ⁻¹' A : Set X)) :
    IsCutStage (Subtype.val ⁻¹' A : Set X) := by
  set Z : Set X := Subtype.val ⁻¹' A
  let k : A ≃ₜ Z :=
    { toFun := fun a => ⟨⟨a.1, hAX a.2⟩, a.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hmanZ : IsTopologicalManifold 3 Z := hman.of_homeomorph k
  have hZ : IsToralPiece Z := TorusTheorem.isToralPiece_of_homeomorph hA k
  have hbd : boundary 3 Z = Canon.manifoldBoundary 3 Z := hmanZ.boundary_eq_other
  refine ⟨isCompact_iff_compactSpace.2 hZ.compactSpace,
    isConnected_iff_connectedSpace.2 hZ.connectedSpace, hmanZ, hr,
    Canon.Chartwise.discsRetreat_of_isPi1Injective rfl (hbd ▸ hZ.isPi1Injective), fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨τ⟩ := hZ.nonempty_torus y (hbd ▸ hy)
  refine ⟨fun σ => (Circle.isEmpty_homeomorph_prod_sphere Circle).false (τ.symm.trans ?_)⟩
  refine ((IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr ?_)).trans σ
  rw [Manifold3.image_connectedComponentIn_of_isEmbedding IsEmbedding.subtypeVal (hbd ▸ hy)]
  show _ = connectedComponentIn (Subtype.val '' boundary 3 Z) _
  rw [hbd]

/-- The frontier lies in the edge of the whole piece. -/
theorem mem_edgeSet_univ (hc : IsClosed X) (hman : IsTopologicalManifold 3 X) {x : X}
    (hx : (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X) : x ∈ edgeSet (univ : Set X) := by
  refine ⟨(Homeomorph.Set.univ X).symm x, ?_, rfl⟩
  rw [← TopManifold.image_boundary (Homeomorph.Set.univ X).symm]
  exact mem_image_of_mem _ ((mem_boundary_iff_mem_frontier hc hman x).2 hx)

namespace IsSeifertBand

variable {t t₁ d : ℕ} {h : ∀ x : X, FundamentalGroup X x}
  {β : Circle × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **The map across a band**: a map of the level to the circle, one on the cut piece, with no
lift on the frontier. -/
theorem exists_circle_band (hb : IsSeifertBand X h β) (hX : IsCompact X) :
    ∃ g : C(X, Circle),
      (∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) ∈ seifertCut X β → g x = 1) ∧
      ¬ ∃ θ : X → ℝ, ContinuousOn θ {x : X | (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X} ∧
        ∀ x : X, (x : EuclideanSpace ℝ (Fin 3)) ∈ frontier X → Circle.exp (θ x) = g x := by
  classical
  have hC := (hb.isCompact_seifertCut hX).isClosed
  have h12 : seifertBandBox 1 ⊆ seifertBandBox 2 := seifertBandBox_mono one_le_two
  let height : EuclideanSpace ℝ (Fin 3) → Circle := fun y =>
    Circle.exp (π * ((Function.invFunOn β (seifertBandBox 2) y).2.2 + 1))
  have hheight : ∀ p ∈ seifertBandBox 2, height (β p) = Circle.exp (π * (p.2.2 + 1)) :=
    fun p hp => by
      show Circle.exp (π * ((Function.invFunOn β (seifertBandBox 2) (β p)).2.2 + 1)) = _
      rw [hb.injOn.leftInvOn_invFunOn hp]
  let G : EuclideanSpace ℝ (Fin 3) → Circle := fun y =>
    if y ∈ seifertCut X β then 1 else height y
  have hband : ∀ p ∈ seifertBandBox 1, G (β p) = Circle.exp (π * (p.2.2 + 1)) := fun p hp => by
    by_cases hm : β p ∈ seifertCut X β
    · obtain ⟨q, hq, hqp⟩ := hb.inter_seifertCut.subset ⟨hm, mem_image_of_mem β hp⟩
      have hq2 : q ∈ seifertBandBox 2 := ⟨trivial, hq.2.1, by
        rcases hq.2.2 with h3 | h3 <;> rw [h3] <;> norm_num⟩
      obtain rfl := hb.injOn hq2 (h12 hp) hqp
      rw [show G (β q) = 1 from if_pos hm]
      rcases hq.2.2 with h3 | h3 <;> rw [h3]
      · simp
      · rw [show π * ((1 : ℝ) + 1) = 2 * π by ring, Circle.exp_two_pi]
    · rw [show G (β p) = height (β p) from if_neg hm, hheight p (h12 hp)]
  have hG : ContinuousOn G X := by
    rw [← hb.union_seifertCut]
    refine ContinuousOn.union_of_isClosed (continuousOn_const.congr fun y hy => if_pos hy)
      (continuousOn_image_of_comp (isCompact_seifertBandBox 1) (hb.continuousOn.mono h12)
        ((by fun_prop : Continuous fun p : Circle × ℝ × ℝ =>
          Circle.exp (π * (p.2.2 + 1))).continuousOn.congr hband))
      hC ((isCompact_seifertBandBox 1).image_of_continuousOn (hb.continuousOn.mono h12)).isClosed
  refine ⟨⟨fun x => G x, hG.comp_continuous continuous_subtype_val fun x => x.2⟩,
    fun x hx => if_pos hx, ?_⟩
  rintro ⟨θ, hθc, hθ⟩
  obtain ⟨τ, hτc, hτr, hτe, hτarc⟩ := hb.exists_arc hX (Or.inl rfl)
  have hτF : ∀ w, τ w ∈ frontier X := fun w =>
    connectedComponentIn_subset _ _ (hτr.subset (mem_range_self w))
  let γ : ℝ → X := fun s =>
    ⟨τ (1, Circle.exp (s * (π / 3))), hX.isClosed.frontier_subset (hτF _)⟩
  have hγc : Continuous γ := (hτc.comp (by fun_prop)).subtype_mk _
  let f : ℝ → ℝ := fun s => θ (γ s)
  have hf : Continuous f := hθc.comp_continuous hγc fun s => hτF _
  have hfexp : ∀ s, Circle.exp (f s) = G (γ s) := fun s => hθ _ (hτF _)
  -- on the arc off the band the lift is constant
  have harc : ∀ s ∈ Icc (1 : ℝ) 5, Circle.exp (f s) = Circle.exp ((fun _ => (0 : ℝ)) s) :=
    fun s hs => by
      rw [hfexp, show G (γ s) = 1 from if_pos (hτarc 1 (s * (π / 3))
        ⟨by nlinarith [hs.1, pi_pos], by nlinarith [hs.2, pi_pos]⟩).2]
      simp
  -- on the band it follows the height
  have hacross : ∀ s ∈ Icc (-1 : ℝ) 1,
      Circle.exp (f s) = Circle.exp ((fun s : ℝ => π * (s + 1)) s) := fun s hs => by
    rw [hfexp]
    show G (τ (1, Circle.exp (s * (π / 3)))) = _
    rw [hτe 1 s ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    exact hband (1, 0, s) ⟨trivial, ⟨le_rfl, zero_le_one⟩, hs⟩
  have hconst : ∀ {a b : ℝ} {u : ℝ → ℝ}, a ≤ b → Continuous u →
      (∀ s ∈ Icc a b, Circle.exp (f s) = Circle.exp (u s)) → f a - u a = f b - u b := by
    intro a b u hab hu he
    exact isPreconnected_Icc.constant_of_mapsTo (T := range fun n : ℤ => (n : ℝ) * (2 * π))
      (f := fun s => f s - u s)
      (isDiscrete_iff_discreteTopology.2 (by
        refine DiscreteTopology.of_forall_le_dist (two_pi_pos) ?_
        rintro ⟨_, m, rfl⟩ ⟨_, n, rfl⟩ hne
        have hmn : m - n ≠ 0 := sub_ne_zero.2 fun h => hne (by rw [h])
        show 2 * π ≤ |(m : ℝ) * (2 * π) - n * (2 * π)|
        rw [← sub_mul, abs_mul, abs_of_pos two_pi_pos, ← Int.cast_sub, ← Int.cast_abs]
        exact le_mul_of_one_le_left two_pi_pos.le (by exact_mod_cast Int.one_le_abs hmn)))
      (hf.sub hu).continuousOn
      (fun s hs => (Circle.exp_eq_exp.1 (he s hs)).elim fun n hn => ⟨n, by linarith⟩)
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
  have h1 := hconst (by norm_num : (-1 : ℝ) ≤ 1) (u := fun s => π * (s + 1)) (by fun_prop) hacross
  have h2 := hconst (by norm_num : (1 : ℝ) ≤ 5) (u := fun _ => 0) continuous_const harc
  have hloop : f 5 = f (-1) := by
    show θ (γ 5) = θ (γ (-1))
    congr 1
    refine Subtype.ext ?_
    show τ _ = τ _
    rw [← Circle.exp_sub_two_pi (5 * (π / 3))]
    congr 3
    ring
  nlinarith [pi_pos]

/-- **The depth step of a cut**: the cut piece has one torus or less depth. -/
theorem exists_depth_seifertCut (hX : IsSeifertLevel t X h) (hb : IsSeifertBand X h β)
    {h₁ : ∀ x : seifertCut X β, FundamentalGroup (seifertCut X β) x}
    (hX₁ : IsSeifertLevel t₁ (seifertCut X β) h₁) (hd : HasDepthLE X d) :
    IsConnected (frontier (seifertCut X β)) ∨ ∃ e < d, HasDepthLE (seifertCut X β) e := by
  refine or_iff_not_imp_left.2 fun hne₁ => ?_
  have hXc := hX.polyhedron.isCompact
  have hne : ¬ IsConnected (frontier X) := fun hcon => by
    refine hb.components_ne ?_
    have hF : ∀ e : ℝ, e = 0 ∨ e = 1 → β (1, e, 0) ∈ frontier X := fun e he => by
      have he' : ((1 : Circle), e, (0 : ℝ)) ∈ seifertBandBox 2 :=
        ⟨trivial, by rcases he with rfl | rfl <;> norm_num, by norm_num, by norm_num⟩
      exact (hb.mem_frontier_iff _ he').2 he
    rw [hcon.isPreconnected.connectedComponentIn (hF 0 (Or.inl rfl)),
      hcon.isPreconnected.connectedComponentIn (hF 1 (Or.inr rfl))]
  obtain ⟨g, hg1, hgno⟩ := hb.exists_circle_band hXc
  have hsub : seifertCut X β ⊆ X := sdiff_subset
  let Z : Set X := Subtype.val ⁻¹' seifertCut X β
  have hY : IsCutStage (univ : Set X) := by
    rw [← Subtype.coe_preimage_self X]
    refine isCutStage_preimage subset_rfl hX.isManifold
      (isToralPiece_of_not_isConnected_frontier hXc hX.isConnected hX.isIrreducible hX.isManifold
        hX.tori hne) ?_
    rw [Subtype.coe_preimage_self]
    exact fun f hf _ _ => ⟨f, hf, fun _ _ => mem_univ _, fun _ _ => rfl⟩
  let k : Z ≃ₜ seifertCut X β :=
    { toFun := fun z => ⟨z.1.1, z.2⟩
      invFun := fun a => ⟨⟨a.1, hsub a.2⟩, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hr : Canon.Chartwise.DiscsRetreat univ Z := by
    refine .of_injective ⟨fun z => ⟨z.1, mem_univ _⟩, by fun_prop⟩ (fun _ => rfl) fun z => ?_
    refine Canon.fundamentalGroup_map_injective_of_comp
      (g := (⟨Subtype.val, continuous_subtype_val⟩ : C((univ : Set X), X))) ?_
    intro a b hab
    refine (Canon.bijective_fundamentalGroup_map_homeomorph k z).1
      (hb.injective_map_seifertCut hX (k z) ?_)
    let ι : C(seifertCut X β, X) := ⟨inclusion hsub, continuous_inclusion hsub⟩
    have key : ∀ p, FundamentalGroup.map (ι.comp (k : C(Z, seifertCut X β))) z p =
        FundamentalGroup.map ι (k z) (FundamentalGroup.map (k : C(Z, seifertCut X β)) z p) :=
      Canon.fundamentalGroup_map_comp_apply ι _ z
    exact (key a).symm.trans (Eq.trans hab (key b))
  have hZ : IsCutStage Z := isCutStage_preimage hsub hX₁.isManifold
    (isToralPiece_of_not_isConnected_frontier hX₁.polyhedron.isCompact hX₁.isConnected
      hX₁.isIrreducible hX₁.isManifold hX₁.tori hne₁) hr
  obtain ⟨e, he, hde⟩ := hd.exists_lt_of_step hY hZ g.continuous
    ⟨fun _ => 0, continuousOn_const, fun x hx => by rw [hg1 x hx, Circle.exp_zero]⟩
    fun ⟨θ, hθc, hθ⟩ => hgno ⟨θ,
      hθc.mono fun x hx => mem_edgeSet_univ hXc.isClosed hX.isManifold hx,
      fun x hx => hθ x (mem_edgeSet_univ hXc.isClosed hX.isManifold hx)⟩
  exact ⟨e, he, hde.of_homeomorph k⟩

end IsSeifertBand

end LowDimensionalTopology.Tower
