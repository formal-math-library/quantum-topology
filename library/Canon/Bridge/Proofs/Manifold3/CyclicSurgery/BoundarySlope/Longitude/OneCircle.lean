/-
A non-separating surface with one circle.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.SwapHalves
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Stages.Standard
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.TowerFrame.Filling
import Canon.Lemmas.Manifold3.BicollarProper
import Canon.Lemmas.Topology.CircleDegree

/-!
# A non-separating surface with one circle

Let the surface of a split with one pair of circles fall into two halves, each with the group of
the second piece.  If the filling along the circles has a cyclic group, so has no capped half
injective in it, and only a disc caps to a surface with cyclic group.  So the surface tubed across
the first piece does not compress, and a filling at distance at least two has no cyclic group.

## Main results

* `CyclicSurgery.Split.CircleHalves.natAbs_le_one`
-/

open Set Function Metric Topology Real FundamentalGroup
open scoped NNReal unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery

/-- A map of a union of two closed path connected sets that do not meet is injective on the group
at each point when it is so on each of the two. -/
theorem injective_map_union {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {A B Y : Set X}
    (hY : A ∪ B = Y) (hA : IsClosed A) (hB : IsClosed B) (hd : Disjoint A B)
    (hAc : IsPathConnected A) (i : C(Y, Z)) (a₀ : A)
    (hinj : Injective (FundamentalGroup.map (i.comp
      ⟨Set.inclusion (hY ▸ subset_union_left), continuous_inclusion _⟩) a₀))
    (y : Y) (hy : (y : X) ∈ A) : Injective (FundamentalGroup.map i y) := by
  have : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.1 hAc
  set iA : C(A, Y) := ⟨Set.inclusion (hY ▸ subset_union_left), continuous_inclusion _⟩
  obtain ⟨y, hyY⟩ := y
  have hy' := FundamentalGroup.map_injective_of_pathConnectedSpace (i.comp iA) hinj ⟨y, hy⟩
  rw [injective_iff_map_eq_one] at hy' ⊢
  intro c hc
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective c
  have hsub : range (fun t => (p t : X)) ⊆ A := by
    rintro _ ⟨t, rfl⟩
    have hpre : IsPreconnected (range fun t => (p t : X)) :=
      isPreconnected_range (by fun_prop)
    have hcov : (range fun t => (p t : X)) ⊆ A ∪ B := by
      rintro _ ⟨s, rfl⟩
      exact hY.ge (p s).2
    by_contra ht
    obtain ⟨z, -, hzA, hzB⟩ := isPreconnected_closed_iff.1 hpre A B hA hB hcov
      ⟨_, mem_range_self 0, by simpa using hy⟩
      ⟨_, mem_range_self t, (hcov (mem_range_self t)).resolve_left ht⟩
    exact disjoint_left.1 hd hzA hzB
  let p' : Path (⟨y, hy⟩ : A) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨p t, hsub (mem_range_self t)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have h1 := hy' (FundamentalGroup.fromPath (qmk p')) hc
  exact congrArg (FundamentalGroup.map iA ⟨y, hy⟩) h1 |>.trans (map_one _)

namespace Split.CircleHalves

open TubedPosition.SolidParam

variable {M : Type} [TopologicalSpace M] [CompactSpace M] {S : Split M} {Fa Fb : Set M} {a b : ℕ}
  (h : S.CircleHalves Fa Fb a b)

include h

omit [CompactSpace M] in
/-- The circle of a half is essential when the torus is incompressible. -/
theorem boundary_ne_one (hT : ∀ q, Injective (FundamentalGroup.map S.torus q)) :
    h.boundary ≠ 1 := by
  intro e
  let γ : C(Circle, Circle × Circle) :=
    ⟨fun u => (u, Circle.exp (π * a / S.num)), by fun_prop⟩
  have h1 : (h.leftCircle).Nullhomotopic :=
    (representsLoop_circleClass h.leftCircle).eq_one_iff_nullhomotopic.1 e
  have h2 : (S.torus.comp γ).Nullhomotopic := by
    rw [show S.torus.comp γ =
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Fa, M)).comp h.leftCircle from rfl]
    exact h1.comp_right _
  have h3 : γ.Nullhomotopic := by
    refine (representsLoop_circleClass γ).eq_one_iff_nullhomotopic.1
      (hT (γ 1) (Eq.trans ?_ (map_one _).symm))
    exact ((representsLoop_circleClass γ).map S.torus).eq_one_iff_nullhomotopic.2 h2
  have h4 : ((⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp γ).Nullhomotopic :=
    h3.comp_right _
  have h5 := Circle.degree_eq_zero_iff_nullhomotopic.2 h4
  rw [show (⟨Prod.fst, continuous_fst⟩ : C(Circle × Circle, Circle)).comp γ =
    ⟨fun z : Circle => z ^ (1 : ℤ), continuous_zpow 1⟩ from
      ContinuousMap.ext fun z => (zpow_one z).symm, Circle.degree_zpow] at h5
  exact one_ne_zero h5

omit [CompactSpace M] in
/-- With one pair of circles the first piece meets the torus in the annulus. -/
theorem pieceOne_inter_range_torus : S.surface ∪ S.pieceOne ∩ range S.torus = S.tubedAt 1 := by
  refine Subset.antisymm ?_
    (union_subset subset_union_left ?_)
  · rintro y (hy | ⟨hy, ⟨⟨u, θ⟩, rfl⟩⟩)
    · exact .inl hy
    · have hθ : θ ∈ negAngles S.num := (S.collar_mem_pieceOne ((u, θ), 0)).1 hy
      rw [← strandArcs_range S.num_pos, h.num_eq, Finset.range_one, strandArcs_singleton] at hθ
      obtain ⟨t, ht, rfl⟩ := hθ
      exact .inr ⟨(u, t), ⟨trivial, by simpa using ht⟩, by rw [h.num_eq]⟩
  · intro y hy
    refine .inr ⟨S.annulus_subset_pieceOne odd_one hy, ?_⟩
    obtain ⟨⟨u, t⟩, -, rfl⟩ := hy
    exact mem_range_self _

/-- **The capped half in the filling along the circles.** If the capped halves are injective in
the stage of the first piece, each half having the group of the second piece, then a capped half
is injective in the filling. -/
theorem injective_map_capped {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [SecondCountableTopology W] {P : TubedPosition W} (E : P.SolidParam) (hnum : P.num = S.num)
    {j : M → W} (hj : IsEmbedding j)
    (hpos : ∀ q (r : ℝ≥0), P.chart (q, r) = j (S.collar (q, r)))
    (hone : P.pieceOne = j '' S.pieceOne) (htwo : P.pieceTwo = j '' S.pieceTwo)
    (hW : Canon.manifoldInterior 3 W = univ) (hor : Canon.IsOrientableManifold 3 W)
    (hflat : ∀ x ∈ P.surface, x ∉ range P.chart →
      ∃ Φ : OpenPartialHomeomorph W (EuclideanSpace ℝ (Fin 2) × ℝ), x ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ P.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ P.outer ↔ (Φ y).2 ≤ 0))
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (ha : ∀ y, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Fa, M)) y))
    (hb : ∀ y, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Fb, M)) y))
    (hbija : ∀ y, Bijective (FundamentalGroup.map
      (⟨Set.inclusion (h.subset_left.trans inter_subset_right), continuous_inclusion _⟩ :
        C(Fa, S.pieceTwo)) y))
    (hbijb : ∀ y, Bijective (FundamentalGroup.map
      (⟨Set.inclusion (h.symm.subset_left.trans inter_subset_right), continuous_inclusion _⟩ :
        C(Fb, S.pieceTwo)) y))
    (hne : h.boundary ≠ 1) (hne' : h.symm.boundary ≠ 1)
    (hcomp : ¬ ∀ x, Injective (FundamentalGroup.map
      (⟨Set.inclusion (S.tubedAt_subset_pieceOne 0), continuous_inclusion _⟩ :
        C(S.tubedAt 1, S.pieceOne)) x)) :
    Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(capped (Fa := Fa) (a := a) E (j := j), W))
      (toCapped (a := a) E hj h.base)) := by
  have : T2Space M := hj.t2Space
  have : PathConnectedSpace (S.tubedAt 1) :=
    isPathConnected_iff_pathConnectedSpace.1 h.isPathConnected_tubedAt
  have hcomp' : ∀ x, ¬ Injective (FundamentalGroup.map
      (⟨Set.inclusion (S.tubedAt_subset_pieceOne 0), continuous_inclusion _⟩ :
        C(S.tubedAt 1, S.pieceOne)) x) := fun x hx => hcomp fun y =>
    FundamentalGroup.map_injective_of_pathConnectedSpace _ hx y
  have hsurf : P.surface = j '' S.surface := by
    rw [TubedPosition.surface, hone, htwo, ← image_inter hj.injective]; rfl
  have hA : IsArcs P.num (negAngles P.num) :=
    strandArcs_range P.num_pos ▸ isArcs_strandArcs P.num_pos _
  have hX := E.hasHalfCharts_stage hA hflat
  have hXcl := E.isClosed_stage hA.isClosed
  obtain ⟨C, hC, hup⟩ := hX.exists_collar hXcl hW
  rw [E.frontier_stage hA hflat] at hC
  -- the exchanged side
  have hpos' : ∀ q (r : ℝ≥0), P.swap.chart (q, r) = j (S.swap.collar (q, r)) := fun q r => by
    show P.chart ((q.1, q.2 * Circle.exp (π / P.num)), (r : ℝ)) =
      j (S.collar ((q.1, q.2 * Circle.exp (π / S.num)), r))
    rw [hpos, hnum]
  have hsurf' : P.swap.surface = j '' S.swap.surface := by
    rw [P.swap_surface, S.swap_surface, hsurf]
  have hflat' := P.exists_flat_chart_swap hflat
  have hcapY : capped (Fa := Fa) (a := a) E (j := j) ∪ capped (Fa := Fb) (a := b) E (j := j) =
      C.surface := (h.capped_union E hnum hsurf).trans hC.symm
  have hd := h.disjoint_capped E hnum hj hpos hsurf
  have hin : C.surface ⊆ E.stage (negAngles P.num) ∩ E.swap.stage (negAngles P.num) := by
    rw [hC, E.stage_inter_swap_stage]
  let iA : C(C.surface, E.stage (negAngles P.num)) :=
    ⟨Set.inclusion (hin.trans inter_subset_left), continuous_inclusion _⟩
  let iB : C(C.surface, E.swap.stage (negAngles P.num)) :=
    ⟨Set.inclusion (hin.trans inter_subset_right), continuous_inclusion _⟩
  have hhalf : ∀ {F G : Set M} {c e : ℕ} (k : S.CircleHalves F G c e),
      (∀ y, Bijective (FundamentalGroup.map
        (⟨Set.inclusion (k.subset_left.trans inter_subset_right), continuous_inclusion _⟩ :
          C(F, S.pieceTwo)) y)) →
      ∀ hsub : capped (Fa := F) (a := c) E (j := j) ⊆ C.surface,
        ∃ a₀, Injective (FundamentalGroup.map
          (iB.comp ⟨Set.inclusion hsub, continuous_inclusion _⟩) a₀) := by
    intro F G c e k hbij hsub
    have hset := k.capped_swap E hnum (j := j)
    let T : C(capped (Fa := F) (a := e) E.swap (j := j),
        capped (Fa := F) (a := c) E (j := j)) :=
      ⟨Homeomorph.setCongr hset, (Homeomorph.setCongr hset).continuous⟩
    have hT : ∀ x, Bijective (FundamentalGroup.map T x) := fun x =>
      FundamentalGroup.map_homeomorph_bijective (Homeomorph.setCongr hset) x
    have hinj := k.swapped.injective_map_capped_stage_of_bijective E.swap hnum hj hpos' hsurf' hW
      hflat' htwo h₂ (hbij k.swapped.base)
      ((iB.comp ⟨Set.inclusion hsub, continuous_inclusion _⟩).comp T) fun _ => rfl
    refine ⟨T (toCapped (a := e) E.swap hj k.swapped.base), fun x y hxy => ?_⟩
    obtain ⟨x, rfl⟩ := (hT _).2 x
    obtain ⟨y, rfl⟩ := (hT _).2 y
    exact congrArg _ (hinj ((FundamentalGroup.map_comp_apply _ T _ x).trans
      (hxy.trans (FundamentalGroup.map_comp_apply _ T _ y).symm)))
  have hinjA : ∀ y, Injective (FundamentalGroup.map iA y) := by
    intro y
    rcases hcapY.ge y.2 with hy | hy
    · exact injective_map_union hcapY (h.isClosed_capped E hj.continuous)
        (h.symm.isClosed_capped E hj.continuous) hd
        (h.isPathConnected_capped E hnum hpos hj.continuous) iA _
        (h.injective_map_capped_stage E hnum hj hpos hsurf hW hor hflat hone h₁ (ha _) (hb _)
          hne (hcomp' _) (iA.comp _) fun _ => rfl) y hy
    · exact injective_map_union ((union_comm _ _).trans hcapY)
        (h.symm.isClosed_capped E hj.continuous) (h.isClosed_capped E hj.continuous) hd.symm
        (h.symm.isPathConnected_capped E hnum hpos hj.continuous) iA _
        (h.symm.injective_map_capped_stage E hnum hj hpos hsurf hW hor hflat hone h₁ (hb _) (ha _)
          hne' (hcomp' _) (iA.comp _) fun _ => rfl) y hy
  have hinjB : ∀ y, Injective (FundamentalGroup.map iB y) := by
    intro y
    rcases hcapY.ge y.2 with hy | hy
    · obtain ⟨a₀, ha₀⟩ := hhalf h hbija (hcapY ▸ subset_union_left)
      exact injective_map_union hcapY (h.isClosed_capped E hj.continuous)
        (h.symm.isClosed_capped E hj.continuous) hd
        (h.isPathConnected_capped E hnum hpos hj.continuous) iB a₀ ha₀ y hy
    · obtain ⟨a₀, ha₀⟩ := hhalf h.symm hbijb (hcapY ▸ subset_union_right)
      exact injective_map_union ((union_comm _ _).trans hcapY)
        (h.symm.isClosed_capped E hj.continuous) (h.isClosed_capped E hj.continuous) hd.symm
        (h.symm.isPathConnected_capped E hnum hpos hj.continuous) iB a₀ ha₀ y hy
  -- the surface is injective
  have hcov := E.stage_union_swap_stage
  have hglob := injective_map_of_sides
    (nice_of_isTopologicalManifold (TopManifold.IsTopologicalManifold.ofOther hor.1)) C hXcl
    (E.swap.isClosed_stage hA.isClosed) hcov hin (by rw [hC, E.stage_inter_swap_stage])
    (fun s t ht => (hup s t).2 ht) (fun s t ht => by
      rcases (lt_or_eq_of_le ht) with ht | rfl
      · exact (hcov.ge (mem_univ _)).resolve_left fun hm => (not_le.2 ht) ((hup s t).1 hm)
      · rw [C.collar_zero]
        exact (hin s.2).2) hinjA hinjB
  intro x y hxy
  have hsub : capped (Fa := Fa) (a := a) E (j := j) ⊆ C.surface := hcapY ▸ subset_union_left
  let inc : C(capped (Fa := Fa) (a := a) E (j := j), C.surface) :=
    ⟨Set.inclusion hsub, continuous_inclusion _⟩
  let v : C(C.surface, W) := ⟨Subtype.val, continuous_subtype_val⟩
  refine h.injective_map_capped_stage E hnum hj hpos hsurf hW hor hflat hone h₁ (ha _) (hb _)
    hne (hcomp' _) (iA.comp inc) (fun _ => rfl) ?_
  exact (FundamentalGroup.map_comp_apply iA inc _ x).trans ((congrArg _ (hglob _
    ((FundamentalGroup.map_comp_apply v inc _ x).symm.trans (hxy.trans
      (FundamentalGroup.map_comp_apply v inc _ y))))).trans
    (FundamentalGroup.map_comp_apply iA inc _ y).symm)

/-- **One circle.** For a flat split with one pair of circles whose surface falls into two
injective halves with the group of the second piece, two cyclic fillings, the first along the
circles, have distance at most one. -/
theorem natAbs_le_one (hor : Canon.IsOrientableManifold 3 M)
    (hbd : range S.torus = TopManifold.boundary 3 M)
    (hflat : ∀ n ∈ S.surface, n ∉ range S.collar →
      ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 2) × ℝ), n ∈ Φ.source ∧
        ∀ y ∈ Φ.source, (y ∈ S.pieceOne ↔ 0 ≤ (Φ y).2) ∧ (y ∈ S.pieceTwo ↔ (Φ y).2 ≤ 0))
    (h₁ : IsPathConnected S.pieceOne) (h₂ : IsPathConnected S.pieceTwo)
    (hT : ∀ q, Injective (FundamentalGroup.map S.torus q))
    (ha : ∀ y, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Fa, M)) y))
    (hb : ∀ y, Injective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(Fb, M)) y))
    (hbija : ∀ y, Bijective (FundamentalGroup.map
      (⟨Set.inclusion (h.subset_left.trans inter_subset_right), continuous_inclusion _⟩ :
        C(Fa, S.pieceTwo)) y))
    (hbijb : ∀ y, Bijective (FundamentalGroup.map
      (⟨Set.inclusion (h.symm.subset_left.trans inter_subset_right), continuous_inclusion _⟩ :
        C(Fb, S.pieceTwo)) y))
    (hF : Manifold3.IsBoundaryIncompressibleRel (range S.torus) S.surface)
    {p q : ℤ} (hpq : IsCoprime p q) {W₁ W₂ : Type} [TopologicalSpace W₁] [TopologicalSpace W₂]
    (hW₁ : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u, 1)) W₁)
    (hW₂ : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
      (fun _ u => S.torus (u ^ p, u ^ q)) W₂)
    (hc₁ : ∀ x : W₁, IsCyclic (FundamentalGroup W₁ x))
    (hc₂ : ∀ x : W₂, IsCyclic (FundamentalGroup W₂ x)) : q.natAbs ≤ 1 := by
  by_contra! hq
  have := hor.1.t2Space
  obtain ⟨W, _, j, P, E, hW2, hWc, hWs, hWint, hWor, hjc, hnum, hone, htwo, -, hpos, hflatW⟩ :=
    S.exists_standard_position hor hbd hflat
  have hj := hjc.isEmbedding
  have hsurf : P.surface = j '' S.surface := by
    rw [TubedPosition.surface, hone, htwo, ← image_inter hj.injective]; rfl
  have hne := h.boundary_ne_one hT
  suffices hcyc : IsCyclic (FundamentalGroup (capped (Fa := Fa) (a := a) E (j := j))
      (toCapped (a := a) E hj h.base)) from
    hne (@Subsingleton.elim _
      (h.subsingleton_of_isCyclic E hnum hj hpos hsurf hWint hflatW hWor hcyc) _ _)
  have hsurj := h.surjective_map_capped E hnum hj hpos hsurf hWint hflatW
  by_cases hcomp : ∀ x, Injective (FundamentalGroup.map
      (⟨Set.inclusion (S.tubedAt_subset_pieceOne 0), continuous_inclusion _⟩ :
        C(S.tubedAt 1, S.pieceOne)) x)
  · -- the tubed surface in the distant filling
    obtain ⟨j₂, P₂, hj₂, -, hone₂, htwo₂, hK₂, -, -, hall⟩ := S.exists_injective_of_flat hpq
      (by rw [Int.abs_eq_natAbs]; omega) hbd ⟨fun u => (u ^ p, u ^ q), by fun_prop⟩
      (ContinuousMap.Homotopic.refl _) hW₂ hT hF
      (h.pieceOne_inter_range_torus ▸ h.isPathConnected_tubedAt) h₂ hflat
    have htub : P₂.tubed = j₂ '' S.tubedAt 1 := by
      rw [← h.pieceOne_inter_range_torus, image_union, image_inter hj₂.injective, ← hK₂,
        TubedPosition.tubed, TubedPosition.surface, hone₂, htwo₂, ← image_inter hj₂.injective,
        ← inter_assoc, inter_right_comm, inter_eq_left.2 (image_subset_range _ _), surface]
    let e : C(S.tubedAt 1, P₂.tubed) :=
      ⟨fun y => ⟨j₂ y, htub ▸ mem_image_of_mem j₂ y.2⟩,
        (hj₂.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have he : IsHomeomorph e := by
      refine isHomeomorph_iff_isEmbedding_surjective.2
        ⟨.of_comp e.continuous continuous_subtype_val (hj₂.isEmbedding.comp .subtypeVal),
          fun z => ?_⟩
      obtain ⟨y, hy, hyz⟩ := htub.le z.2
      exact ⟨⟨y, hy⟩, Subtype.ext hyz⟩
    have heb : ∀ y, Bijective (FundamentalGroup.map e y) := fun y =>
      FundamentalGroup.map_homeomorph_bijective he.homeomorph y
    let i₂ : C(P₂.tubed, P₂.pieceOne) :=
      ⟨Set.inclusion (union_subset inter_subset_left inter_subset_left), continuous_inclusion _⟩
    have hpiece : ∀ x, Injective (FundamentalGroup.map i₂ x) := fun x => by
      obtain ⟨y, rfl⟩ := he.bijective.2 x
      intro c c' hc
      obtain ⟨c, rfl⟩ := (heb y).2 c
      obtain ⟨c', rfl⟩ := (heb y).2 c'
      refine congrArg _ (hcomp y ?_)
      let f : C(S.tubedAt 1, S.pieceOne) :=
        ⟨Set.inclusion (S.tubedAt_subset_pieceOne 0), continuous_inclusion _⟩
      let j₁ : C(S.pieceOne, P₂.pieceOne) :=
        ⟨fun z => ⟨j₂ z, hone₂ ▸ mem_image_of_mem j₂ z.2⟩,
          (hj₂.continuous.comp continuous_subtype_val).subtype_mk _⟩
      have hj₁ : IsHomeomorph j₁ := by
        refine isHomeomorph_iff_isEmbedding_surjective.2
          ⟨.of_comp j₁.continuous continuous_subtype_val (hj₂.isEmbedding.comp .subtypeVal),
            fun z => ?_⟩
        obtain ⟨m, hm, hmz⟩ := hone₂.le z.2
        exact ⟨⟨m, hm⟩, Subtype.ext hmz⟩
      exact (FundamentalGroup.map_homeomorph_bijective hj₁.homeomorph (f y)).1
        ((FundamentalGroup.map_comp_apply j₁ f y c).symm.trans
          ((FundamentalGroup.map_comp_apply i₂ e y c).trans
            (hc.trans ((FundamentalGroup.map_comp_apply i₂ e y c').symm.trans
              (FundamentalGroup.map_comp_apply j₁ f y c')))))
    let v : C(P₂.tubed, W₂) := ⟨Subtype.val, continuous_subtype_val⟩
    have hinj : Injective ((FundamentalGroup.map v (e (h.incl h.base))).comp
        ((FundamentalGroup.map e (h.incl h.base)).comp (FundamentalGroup.map h.incl h.base))) := by
      refine ((hall hpiece _).comp (heb _).1).comp fun c c' hc => ha h.base ?_
      have := congrArg (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(S.tubedAt 1, M)) (h.incl h.base)) hc
      exact (FundamentalGroup.map_comp_apply _ h.incl _ c).trans
        (this.trans (FundamentalGroup.map_comp_apply _ h.incl _ c').symm)
    have := hc₂ (v (e (h.incl h.base)))
    have := isCyclic_of_injective _ hinj
    exact isCyclic_of_surjective _ hsurj
  · -- the capped half in the filling along the circles
    have hcap := h.injective_map_capped E hnum hj hpos hone htwo hWint hWor hflatW h₁ h₂ ha hb
      hbija hbijb hne (h.symm.boundary_ne_one hT) hcomp
    have : PathConnectedSpace M := pathConnectedSpace_iff_univ.2
      (S.union_eq_univ ▸ h₁.union h₂ ⟨h.base, (h.subset_left h.base.2)⟩)
    have hW₁' : Manifold3.IsDehnFilling M (fun _ : Unit => range S.torus)
        (fun _ u => S.torus (u ^ (1 : ℤ), u ^ (0 : ℤ))) W₁ := by simpa using hW₁
    obtain ⟨-, -, j₁, g, hg⟩ := id hW₁'
    let m : M := S.circle a 1
    let J : C(M, W) := ⟨j, hj.continuous⟩
    let γ : C(Circle, M) := ⟨fun u => S.torus (u ^ (1 : ℤ), u ^ (0 : ℤ)), by fun_prop⟩
    let D : C(ℂ, W) := ⟨fun z => E.hat (z, 1), E.isOpenEmbedding_hat.continuous.comp (by fun_prop)⟩
    have hnull : (J.comp γ).Nullhomotopic := by
      rw [show J.comp γ = D.comp ⟨fun u : Circle => (u : ℂ), by fun_prop⟩ from
        ContinuousMap.ext fun u => by
          show j (S.torus (u ^ (1 : ℤ), u ^ (0 : ℤ))) = E.hat ((u : ℂ), 1)
          rw [Split.hat_rim E hpos, zpow_one, zpow_zero]]
      exact ((contractible_iff_id_nullhomotopic ℂ).1 inferInstance).comp_right D |>.comp_left _
    have hkill : Canon.KillsLoopsThrough (FundamentalGroup.map J m) γ := fun u c l => by
      refine Eq.trans ?_ (Canon.killsLoopsThrough_of_nullhomotopic
        (MonoidHom.id (FundamentalGroup W (J m))) hnull u (c.map J.continuous) l)
      refine congrArg qmk ?_
      beta_reduce
      rw [Path.map_trans, Path.map_trans, ← Path.map_symm]
      rfl
    obtain ⟨Φ, hΦ⟩ := exists_hom_of_killsLoopsThrough S.torus
      (S.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkLeft 0)) isCoprime_one_left
      hW₁' hg m (FundamentalGroup.map J m) hkill
    have := hc₁ (j₁ m)
    have : IsCyclic Φ.range := isCyclic_of_surjective Φ.rangeRestrict Φ.rangeRestrict_surjective
    let v : C(capped (Fa := Fa) (a := a) E (j := j), W) := ⟨Subtype.val, continuous_subtype_val⟩
    have hmem : ∀ c, FundamentalGroup.map v (toCapped (a := a) E hj h.base) c ∈ Φ.range := by
      intro c
      obtain ⟨c, rfl⟩ := hsurj c
      refine ⟨FundamentalGroup.map ⟨j₁, hg.1.continuous⟩ m
        (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ h.base c), ?_⟩
      refine (DFunLike.congr_fun hΦ _).trans ?_
      exact (FundamentalGroup.map_comp_apply J _ h.base c).symm.trans
        (FundamentalGroup.map_comp_apply v (toCapped (a := a) E hj) h.base c)
    let Ψ : FundamentalGroup (capped (Fa := Fa) (a := a) E (j := j))
        (toCapped (a := a) E hj h.base) →* Φ.range :=
      MonoidHom.mk' (fun c => ⟨_, hmem c⟩) fun c c' => Subtype.ext (map_mul _ c c')
    exact isCyclic_of_injective Ψ fun c c' (e : Ψ c = Ψ c') => hcap (congrArg Subtype.val e :)

end Split.CircleHalves

end CyclicSurgery

end
