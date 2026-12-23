/-
The pieces of an irreducible manifold cut along slabs of discs.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.BallRecognition
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Irreducible
import Canon.Lemmas.SkeinStructure.Guts.CollaredPieceManifold
import Canon.Lemmas.TopManifold.FinProd
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# Balls cut out by discs

Cut a compact connected irreducible 3-manifold with boundary along finitely many slabs of proper
discs.  The result is an irreducible manifold, since a ball misses every slab that its sphere
misses, the slab reaching the boundary, and each of its components has boundary.  So a simply
connected component is a ball.

## Main results

* `SkeinStructure.Guts.isTopologicalManifold_compl_slabs`,
  `SkeinStructure.Guts.isIrreducible_compl_slabs`.
* `SkeinStructure.Guts.nonempty_homeomorph_closedBall_compl_slabs`.
-/

open Set Topology Metric Manifold3

noncomputable section

namespace SkeinStructure.Guts

/-- The sign of a side of a slab. -/
private def sideSign (b : Fin 2) : ℝ :=
  if b = 0 then 1 else -1

private theorem sideSign_cases (b : Fin 2) : sideSign b = 1 ∨ sideSign b = -1 := by
  unfold sideSign
  split_ifs <;> simp

/-- The line squeezed onto the interval `(-1, 1)`. -/
private def squeezeUnit (t : ℝ) : ℝ :=
  (Homeomorph.unitBall t : ℝ)

/-- The collars of the sides of finitely many slabs. -/
private def sideCollar {X : Type} {m : ℕ} (s : Fin m → closedBall (0 : ℂ) 1 × ℝ → X)
    (p : (Fin m × (Fin 2 × closedBall (0 : ℂ) 1)) × ℝ) : X :=
  s p.1.1 (p.1.2.2, sideSign p.1.2.1 * (1 - squeezeUnit p.2))

private theorem squeezeUnit_eq (t : ℝ) : squeezeUnit t = (√(1 + ‖t‖ ^ 2))⁻¹ * t :=
  Homeomorph.unitBall_apply_coe t

private theorem abs_squeezeUnit_lt (t : ℝ) : |squeezeUnit t| < 1 :=
  mem_ball_zero_iff.1 (Homeomorph.unitBall t).2

private theorem squeezeUnit_nonpos_iff (t : ℝ) : squeezeUnit t ≤ 0 ↔ t ≤ 0 := by
  have h : (0 : ℝ) < (√(1 + ‖t‖ ^ 2))⁻¹ := by positivity
  rw [squeezeUnit_eq, mul_nonpos_iff]
  exact ⟨fun h' => h'.elim And.right fun h'' => absurd h''.1 h.not_ge, fun h' => .inl ⟨h.le, h'⟩⟩

private theorem isOpenEmbedding_squeezeUnit : IsOpenEmbedding squeezeUnit :=
  isOpen_ball.isOpenEmbedding_subtypeVal.comp Homeomorph.unitBall.isOpenEmbedding

variable {X : Type} [TopologicalSpace X] {m : ℕ} {s : Fin m → closedBall (0 : ℂ) 1 × ℝ → X}

/-- A closed slab is compact. -/
private theorem isCompact_slab {f : closedBall (0 : ℂ) 1 × ℝ → X} (hf : Continuous f) :
    IsCompact (f '' {p | |p.2| ≤ 1}) := by
  have h := (isCompact_univ : IsCompact (univ : Set (closedBall (0 : ℂ) 1))).prod
    (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1))
  rw [show {p : closedBall (0 : ℂ) 1 × ℝ | |p.2| ≤ 1} = univ ×ˢ Icc (-1 : ℝ) 1 by
    ext p; simp [abs_le]]
  exact h.image hf

/-- A slab point lies in the cut when its height is one or more. -/
theorem slab_mem_compl_slabs_iff (hs : ∀ i, IsOpenEmbedding (s i))
    (hd : Pairwise fun i j => Disjoint (range (s i)) (range (s j))) (i : Fin m)
    (p : closedBall (0 : ℂ) 1 × ℝ) :
    s i p ∈ {y | ∀ j, y ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} ↔ 1 ≤ |p.2| := by
  refine ⟨fun h => not_lt.1 fun hlt => h i ⟨p, abs_lt.1 hlt, rfl⟩, ?_⟩
  rintro h j ⟨q, hq, hqp⟩
  obtain rfl : j = i := by
    by_contra hji
    exact disjoint_left.1 (hd hji) ⟨q, rfl⟩ ⟨p, hqp.symm⟩
  rw [(hs j).injective hqp] at hq
  exact h.not_gt (abs_lt.2 hq)

/-- The cut along finitely many slabs has collared frontier. -/
private theorem isCollaredPiece_compl_slabs [T2Space X] (hs : ∀ i, IsOpenEmbedding (s i))
    (hd : Pairwise fun i j => Disjoint (range (s i)) (range (s j))) :
    IsCollaredPiece {y | ∀ j, y ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} (sideCollar s) := by
  set Y := {y | ∀ j, y ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} with hY
  have hYc : IsClosed Y := by
    rw [hY, ofPred_forall]
    exact isClosed_iInter fun i =>
      ((hs i).isOpenMap _ (isOpen_Ioo.preimage continuous_snd)).isClosed_compl
  have habs : ∀ b r, |sideSign b * r| = |r| := fun b r => by
    rcases sideSign_cases b with h | h <;> simp [h]
  have hι : ∀ k : Fin m × Fin 2, IsOpenEmbedding fun t : ℝ =>
      sideSign k.2 * (1 - squeezeUnit t) := fun k => by
    have hne : sideSign k.2 ≠ 0 := by
      rcases sideSign_cases k.2 with h | h <;> simp [h]
    exact (Homeomorph.mulLeft₀ _ hne).isOpenEmbedding.comp
      ((Homeomorph.subLeft (1 : ℝ)).isOpenEmbedding.comp isOpenEmbedding_squeezeUnit)
  have hg : ∀ k : Fin m × Fin 2, IsOpenEmbedding fun p : closedBall (0 : ℂ) 1 × ℝ =>
      s k.1 (p.1, sideSign k.2 * (1 - squeezeUnit p.2)) := fun k =>
    (hs k.1).comp (IsOpenEmbedding.id.prodMap (hι k))
  have hemb : IsOpenEmbedding (sideCollar s) := by
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · have : Continuous fun q : (Fin m × Fin 2) × (closedBall (0 : ℂ) 1 × ℝ) =>
          s q.1.1 (q.2.1, sideSign q.1.2 * (1 - squeezeUnit q.2.2)) :=
        continuous_prod_of_discrete_left.2 fun k => (hg k).continuous
      exact this.comp (by fun_prop :
        Continuous fun p : (Fin m × (Fin 2 × closedBall (0 : ℂ) 1)) × ℝ =>
          ((p.1.1, p.1.2.1), (p.1.2.2, p.2)))
    · rintro ⟨⟨i, b, z⟩, t⟩ ⟨⟨j, b', z'⟩, t'⟩ h
      simp only [sideCollar] at h
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (hd hij) ⟨_, rfl⟩ ⟨_, h.symm⟩
      obtain ⟨rfl, hv⟩ := Prod.ext_iff.1 ((hs i).injective h)
      have h1 := abs_lt.1 (abs_squeezeUnit_lt t)
      have h2 := abs_lt.1 (abs_squeezeUnit_lt t')
      obtain rfl : b = b' := by
        fin_cases b <;> fin_cases b' <;> simp [sideSign] at hv ⊢ <;> linarith
      obtain rfl : t = t' := (hι (i, b)).injective hv
      rfl
    · intro U hU
      rw [show sideCollar s '' U = ⋃ k : Fin m × Fin 2,
          (fun p : closedBall (0 : ℂ) 1 × ℝ => s k.1 (p.1, sideSign k.2 * (1 - squeezeUnit p.2))) ''
            {p | ((k.1, (k.2, p.1)), p.2) ∈ U} by
        ext x
        simp only [mem_iUnion, mem_image, sideCollar]
        constructor
        · rintro ⟨⟨⟨i, b, z⟩, t⟩, hp, rfl⟩
          exact ⟨(i, b), (z, t), hp, rfl⟩
        · rintro ⟨k, p, hp, rfl⟩
          exact ⟨_, hp, rfl⟩]
      exact isOpen_iUnion fun k => (hg k).isOpenMap _ (hU.preimage (by fun_prop))
  have hmem : ∀ k t, sideCollar s (k, t) ∈ Y ↔ t ≤ 0 := fun k t => by
    rw [sideCollar, slab_mem_compl_slabs_iff hs hd, habs,
      abs_of_pos (by linarith [(abs_lt.1 (abs_squeezeUnit_lt t)).2]), ← squeezeUnit_nonpos_iff]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  refine ⟨hYc, hemb, ?_, hmem⟩
  rw [hYc.frontier_eq]
  refine Subset.antisymm (fun y hy => by_contra fun hno => hy.2 ?_) ?_
  · have hopen : IsOpen (⋃ i, s i '' {p | |p.2| ≤ 1})ᶜ :=
      (isCompact_iUnion fun i => isCompact_slab (hs i).continuous).isClosed.isOpen_compl
    refine interior_maximal (fun x hx i ⟨p, hp, hpx⟩ => hx (mem_iUnion.2
      ⟨i, p, (abs_lt.2 hp).le, hpx⟩)) hopen ?_
    rintro hy'
    obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hy'
    have ht1 : |t| = 1 := le_antisymm ht ((slab_mem_compl_slabs_iff hs hd i (z, t)).1 hy.1)
    obtain ⟨b, hb⟩ : ∃ b, sideSign b = t := by
      rcases eq_or_eq_neg_of_abs_eq ht1 with h | h
      · exact ⟨0, by simp [sideSign, h]⟩
      · exact ⟨1, by simp [sideSign, h]⟩
    exact hno ⟨(i, b, z), by simp [sideCollar, squeezeUnit_eq, hb]⟩
  · rintro _ ⟨k, rfl⟩
    refine ⟨(hmem k 0).2 le_rfl, fun hint => ?_⟩
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), sideCollar s (k, t) ∈ interior Y :=
      mem_nhdsWithin_of_mem_nhds ((hemb.continuous.comp
        (Continuous.prodMk_right k)).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hint))
    obtain ⟨t, ht, hpos⟩ := (hev.and self_mem_nhdsWithin).exists
    exact ((hmem k t).1 (interior_subset ht)).not_gt hpos

/-- The cut along finitely many slabs is a manifold. -/
theorem isTopologicalManifold_compl_slabs (hX : TopManifold.IsTopologicalManifold 3 X)
    (hs : ∀ i, IsOpenEmbedding (s i))
    (hd : Pairwise fun i j => Disjoint (range (s i)) (range (s j))) :
    TopManifold.IsTopologicalManifold 3 ↥{y | ∀ j, y ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} :=
  have := hX.t2Space
  (isCollaredPiece_compl_slabs hs hd).isTopologicalManifold hX
    (TopManifold.isTopologicalManifold_fin_prod
      (TopManifold.isTopologicalManifold_fin_prod
        TopManifold.isTopologicalManifold_complexClosedBall 2) m)

/-- The boundary of the cut is its part in the boundary with the sides. -/
theorem mem_boundary_compl_slabs_iff (hX : TopManifold.IsTopologicalManifold 3 X)
    (hs : ∀ i, IsOpenEmbedding (s i))
    (hd : Pairwise fun i j => Disjoint (range (s i)) (range (s j)))
    (y : ↥{y | ∀ j, y ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}}) :
    y ∈ TopManifold.boundary 3 _ ↔ (y : X) ∈ TopManifold.boundary 3 X ∨
      ∃ i p, |p.2| = 1 ∧ s i p = y := by
  have := hX.t2Space
  have h := isCollaredPiece_compl_slabs hs hd
  rw [h.boundary_eq (n := 2) (TopManifold.isTopologicalManifold_fin_prod
      (TopManifold.isTopologicalManifold_fin_prod
        TopManifold.isTopologicalManifold_complexClosedBall 2) m), mem_preimage, mem_union,
    h.frontier_eq]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨⟨i, b, z⟩, hk⟩
    refine ⟨i, (z, sideSign b), ?_, ?_⟩
    · rcases sideSign_cases b with hb | hb <;> simp [hb]
    · simpa [sideCollar, squeezeUnit_eq] using hk
  · rintro ⟨i, ⟨z, t⟩, ht, hy⟩
    rcases eq_or_eq_neg_of_abs_eq (ht : |t| = 1) with rfl | rfl
    · exact ⟨(i, 0, z), by simpa [sideCollar, squeezeUnit_eq, sideSign] using hy⟩
    · exact ⟨(i, 1, z), by simpa [sideCollar, squeezeUnit_eq, sideSign] using hy⟩

/-- The inside of an embedded ball with open inside misses the boundary. -/
private theorem notMem_boundary_of_openBall
    {f : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 → X} (hf : IsEmbedding f)
    (hfo : IsOpen (f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}))
    {x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1} (hx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1) :
    f x ∉ TopManifold.boundary 3 X := by
  let ι : ball (0 : EuclideanSpace ℝ (Fin 3)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    inclusion ball_subset_closedBall
  have hι : IsEmbedding ι := IsEmbedding.inclusion _
  have hj : IsOpenEmbedding (f ∘ ι) := by
    refine ⟨hf.comp hι, ?_⟩
    rw [range_comp, range_inclusion]
    convert hfo using 2
    ext v
    exact mem_ball_zero_iff
  intro hbd
  have h := (TopManifold.mem_boundary_iff_of_isOpenEmbedding hj
    ⟨x.1, mem_ball_zero_iff.2 hx⟩).1 hbd
  rw [← TopManifold.mem_boundary_iff_of_isOpenEmbedding isOpen_ball.isOpenEmbedding_subtypeVal,
    TopManifold.boundary_euclideanSpace] at h
  exact h

/-- An irreducible manifold cut along slabs of proper discs is irreducible. -/
theorem isIrreducible_compl_slabs (hX : TopManifold.IsTopologicalManifold 3 X)
    (hirr : IsIrreducible X) (hs : ∀ i, IsOpenEmbedding (s i))
    (hd : Pairwise fun i j => Disjoint (range (s i)) (range (s j)))
    (hb : ∀ i p, s i p ∈ TopManifold.boundary 3 X ↔ ‖(p.1 : ℂ)‖ = 1) :
    IsIrreducible ↥{y | ∀ j, y ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} := by
  have := hX.t2Space
  set Y := {y | ∀ j, y ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}}
  intro c hc
  -- the collar lies in the interior of the cut, off the boundary
  have hoff : ∀ q, ¬ ((c q : X) ∈ TopManifold.boundary 3 X ∨
      ∃ i p, |p.2| = 1 ∧ s i p = c q) := fun q h =>
    StateSurface.notMem_boundary_of_bicollar hc q ((mem_boundary_compl_slabs_iff hX hs hd _).2 h)
  have hint : ∀ q, (c q : X) ∈ interior Y := fun q => by
    by_contra hn
    have hf : (c q : X) ∈ frontier Y := ⟨subset_closure (c q).2, hn⟩
    rw [(isCollaredPiece_compl_slabs hs hd).frontier_eq] at hf
    obtain ⟨⟨i, b, z⟩, hk⟩ := hf
    refine hoff q (Or.inr ⟨i, (z, sideSign b), ?_, ?_⟩)
    · rcases sideSign_cases b with h | h <;> simp [h]
    · simpa [sideCollar, squeezeUnit_eq] using hk
  have hC : IsOpenEmbedding fun q => (c q : X) := by
    refine ⟨IsEmbedding.subtypeVal.comp hc.isEmbedding, ?_⟩
    obtain ⟨O, hO, hOr⟩ := isOpen_induced_iff.1 hc.isOpen_range
    rw [show range (fun q => (c q : X)) = O ∩ interior Y from ?_]
    · exact hO.inter isOpen_interior
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, rfl⟩
      exact ⟨hOr.symm.subset (mem_range_self q), hint q⟩
    · rintro x ⟨hxO, hxY⟩
      obtain ⟨q, hq⟩ := hOr.subset (show (⟨x, interior_subset hxY⟩ : Y) ∈ Subtype.val ⁻¹' O from hxO)
      exact ⟨q, congrArg Subtype.val hq⟩
  obtain ⟨f, hf, hfo, hfs⟩ := hirr _ hC
  set U := f '' {x | ‖(x : EuclideanSpace ℝ (Fin 3))‖ < 1}
  have hUb : ∀ x ∈ U, x ∉ TopManifold.boundary 3 X := by
    rintro _ ⟨x, hx, rfl⟩
    exact notMem_boundary_of_openBall hf hfo hx
  -- the ball misses the closed slabs
  have hmiss : ∀ i p, |p.2| ≤ 1 → s i p ∉ range f := by
    intro i p hp hpf
    set V := s i '' {q | |q.2| ≤ 1}
    have hV : IsPreconnected V := by
      refine IsPreconnected.image ?_ _ (hs i).continuous.continuousOn
      rw [show {q : closedBall (0 : ℂ) 1 × ℝ | |q.2| ≤ 1} = univ ×ˢ Icc (-1 : ℝ) 1 by
        ext q; simp [abs_le]]
      have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall 0 1).isPreconnected
      exact isPreconnected_univ.prod isPreconnected_Icc
    have hsph : ∀ x : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 → f x ∉ V := by
      rintro x hx ⟨q, hq, hqx⟩
      obtain ⟨u, hu⟩ := hfs.subset (mem_image_of_mem f hx)
      simp only at hu
      rcases (show |q.2| ≤ 1 from hq).lt_or_eq with h | h
      · exact (c (u, 0)).2 i ⟨q, abs_lt.1 h, hqx.trans hu.symm⟩
      · exact hoff (u, 0) (Or.inr ⟨i, q, h, hqx.trans hu.symm⟩)
    have hVU : V ∩ range f ⊆ U := by
      rintro _ ⟨hxV, x, rfl⟩
      refine mem_image_of_mem f (lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2) fun h => ?_)
      exact hsph x h hxV
    rcases hV.subset_or_subset hfo (isCompact_range hf.continuous).isClosed.isOpen_compl
      (disjoint_compl_right_iff_subset.2 (image_subset_range _ _)) (fun x hx => by
        by_cases h : x ∈ range f
        exacts [Or.inl (hVU ⟨hx, h⟩), Or.inr h]) with h | h
    · exact hUb _ (h ⟨(⟨1, by simp⟩, 0), by simp, rfl⟩) ((hb i _).2 (by simp))
    · exact h ⟨p, hp, rfl⟩ hpf
  have hfY : ∀ x, f x ∈ Y := fun x i ⟨p, hp, hpx⟩ => hmiss i p (abs_lt.2 hp).le ⟨x, hpx.symm⟩
  refine ⟨fun x => ⟨f x, hfY x⟩, hf.codRestrict Y hfY, ?_, ?_⟩
  · convert hfo.preimage (continuous_subtype_val : Continuous (Subtype.val : Y → X)) using 1
    ext y
    exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, congrArg Subtype.val h⟩,
      fun ⟨x, hx, h⟩ => ⟨x, hx, Subtype.ext h⟩⟩
  · apply Subtype.val_injective.image_injective
    rw [← image_comp, ← range_comp]
    exact hfs

/-- A simply connected piece of a compact connected irreducible manifold with boundary cut along
slabs of proper discs is a ball. -/
theorem nonempty_homeomorph_closedBall_compl_slabs [CompactSpace X] [ConnectedSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X) (hirr : IsIrreducible X)
    (hXb : (TopManifold.boundary 3 X).Nonempty) (hs : ∀ i, IsOpenEmbedding (s i))
    (hd : Pairwise fun i j => Disjoint (range (s i)) (range (s j)))
    (hb : ∀ i p, s i p ∈ TopManifold.boundary 3 X ↔ ‖(p.1 : ℂ)‖ = 1) {x : X}
    (hx : ∀ j, x ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})
    (hsc : SimplyConnectedSpace
      ↥(connectedComponentIn {y | ∀ j, y ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} x)) :
    Nonempty (↥(connectedComponentIn {y | ∀ j, y ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} x) ≃ₜ
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  have := hX.t2Space
  set Y := {y | ∀ j, y ∉ s j '' {q | q.2 ∈ Ioo (-1 : ℝ) 1}} with hYdef
  have hP := isCollaredPiece_compl_slabs hs hd
  have hY := isTopologicalManifold_compl_slabs hX hs hd
  have := hY.locallyPathConnectedSpace
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hP.isClosed.isCompact
  have hxY : x ∈ Y := hx
  set A := connectedComponent (⟨x, hxY⟩ : Y)
  have hAx : connectedComponentIn Y x = Subtype.val '' A := connectedComponentIn_eq_image hxY
  let e : A ≃ₜ connectedComponentIn Y x :=
    (IsEmbedding.subtypeVal.homeomorphImage A).trans (Homeomorph.setCongr hAx.symm)
  have hAo : IsOpen A := isOpen_connectedComponent
  have : CompactSpace A := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : SimplyConnectedSpace A := e.toHomotopyEquiv.simplyConnectedSpace
  have hAb : ∃ a ∈ A, a ∈ TopManifold.boundary 3 Y := by
    by_contra! h
    have hint : ∀ a ∈ A, (a : X) ∈ interior Y := fun a ha => by
      by_contra hn
      refine h a ha ?_
      rw [hP.boundary_eq (n := 2) (TopManifold.isTopologicalManifold_fin_prod
        (TopManifold.isTopologicalManifold_fin_prod
          TopManifold.isTopologicalManifold_complexClosedBall 2) m)]
      exact Or.inr ⟨subset_closure a.2, hn⟩
    obtain ⟨O, hO, hOA⟩ := isOpen_induced_iff.1 hAo
    have hclopen : IsClopen (Subtype.val '' A) := by
      refine ⟨hP.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent,
        ?_⟩
      rw [show Subtype.val '' A = O ∩ interior Y from ?_]
      · exact hO.inter isOpen_interior
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨hOA.symm.subset ha, hint a ha⟩
      · rintro y ⟨hyO, hyY⟩
        exact ⟨⟨y, interior_subset hyY⟩, hOA.subset hyO, rfl⟩
    obtain ⟨z, hz⟩ := hXb
    rcases isClopen_iff.1 hclopen with h' | h'
    · exact (h'.subset ⟨_, mem_connectedComponent, rfl⟩).elim
    · obtain ⟨a, ha, rfl⟩ := h'.symm.subset (mem_univ z)
      exact h a ha ((mem_boundary_compl_slabs_iff hX hs hd a).2 (Or.inl hz))
  obtain ⟨a, ha, hab⟩ := hAb
  have hAirr : Manifold3.IsIrreducible A := (isIrreducible_compl_slabs hX hirr hs hd hb
    ).of_isOpenEmbedding_of_isClosed_range hAo.isOpenEmbedding_subtypeVal
      (by rw [Subtype.range_coe]; exact isClosed_connectedComponent)
  have hAne : (TopManifold.boundary 3 A).Nonempty :=
    ⟨⟨a, ha⟩, by rw [TopManifold.boundary_subtype_of_isOpen hAo]; exact hab⟩
  exact (nonempty_homeomorph_closedBall_of_simplyConnected (hY.of_isOpen hAo) hAirr hAne).map
    e.symm.trans

end SkeinStructure.Guts

end
