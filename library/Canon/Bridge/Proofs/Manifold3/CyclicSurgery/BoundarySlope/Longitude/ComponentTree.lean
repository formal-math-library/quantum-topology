/-
The tree of a disc at one component of the boundary of a side.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.LevelPush
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.HandleAddition.Step

/-!
# A side with several boundary components

Let a regular level bound a side and `Z` be part of the level, such as all its components but one.
The side without `Z` has the same loops.  When the surface left is not injective, a disc of the
smaller side gives the group of the side a tree with free edges in which the surface left fixes no
vertex, and every loop that gets away from compact sets of the smaller side, as those in `Z` do
and those round the punctures, fixes one.

## Main results

* `CyclicSurgery.bijective_map_diff_level`: the loops of the side without part of the level.
* `CyclicSurgery.LevelSide.exists_componentTree`: the tree.
* `CyclicSurgery.LevelSide.exists_loop_notMem_of_near`: loops round punctures get away.
-/

noncomputable section

open Set Metric Function Topology Canon MulAction
open scoped Manifold ContDiff unitInterval
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace CyclicSurgery

/-- A loop moved by a homotopy of maps is conjugate by the path of its base point. -/
theorem trans_moved_eq {Y : Type*} [TopologicalSpace Y] {x x' : Y} (G : C(I × I, Y))
    (l : Path x x) (l' : Path x' x') (pb : Path x x') (h₀ : ∀ t, G (0, t) = l t)
    (h₁ : ∀ t, G (1, t) = l' t) (hs₀ : ∀ s, G (s, 0) = pb s) (hs₁ : ∀ s, G (s, 1) = pb s) :
    (qmk l).trans (qmk pb) = (qmk pb).trans (qmk l') := by
  let a : Path ((0 : I), (0 : I)) (0, 1) :=
    { toFun := fun t => (0, t), source' := rfl, target' := rfl }
  let b : Path ((0 : I), (1 : I)) (1, 1) :=
    { toFun := fun t => (t, 1), source' := rfl, target' := rfl }
  let c : Path ((0 : I), (0 : I)) (1, 0) :=
    { toFun := fun t => (t, 0), source' := rfl, target' := rfl }
  let d : Path ((1 : I), (0 : I)) (1, 1) :=
    { toFun := fun t => (1, t), source' := rfl, target' := rfl }
  have : ContractibleSpace I :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace (nonempty_Icc.2 zero_le_one)
  have hx : x = G (0, 0) := by rw [h₀, l.source]
  have hx' : x' = G (1, 1) := by rw [h₁, l'.target]
  have h := ((SimplyConnectedSpace.paths_homotopic (a.trans b) (c.trans d)).map G).pathCast hx hx'
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq]
  convert h using 1
  · ext t
    simp only [a, b, Path.trans_apply, Path.cast_coe, Path.map_coe, comp_apply]
    split_ifs <;> simp [h₀, hs₁]
  · ext t
    simp only [c, d, Path.trans_apply, Path.cast_coe, Path.map_coe, comp_apply]
    split_ifs <;> simp [h₁, hs₀]

section Level

variable {N : Type*} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {V : Set N} {h : N → ℝ} (hV : IsOpen V)
  (hh : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ h V)
  (hreg : ∀ y ∈ V, h y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0) {Z : Set N}
  (hZ : ∀ y ∈ Z, h y = 0) {U : Type*} [TopologicalSpace U]
  (i : C(U, {y // y ∈ V ∧ 0 ≤ h y})) (hemb : IsEmbedding i)
  (hi : ∀ y, y ∈ range i ↔ (y : N) ∉ Z)

include hV hh hreg hZ in
/-- A loop that avoids a closed set is moved off the part of the level in the complement of that
set, along a path there. -/
theorem exists_moved_loop {K : Set N} (hK : IsClosed K)
    {x : {y // y ∈ V ∧ 0 ≤ h y}} (l : Path x x) (hl : ∀ t, (l t : N) ∉ K) :
    ∃ (x' : {y // y ∈ V ∧ 0 ≤ h y}) (pb : Path x x') (l' : Path x' x'),
      (qmk l).trans (qmk pb) = (qmk pb).trans (qmk l') ∧
      (∀ t, (l' t : N) ∉ Z ∧ (l' t : N) ∉ K) ∧ ((x : N) ∉ Z → ∀ t, (pb t : N) ∉ Z) := by
  let j : C({y // y ∈ V \ K ∧ 0 ≤ h y}, {y // y ∈ V ∧ 0 ≤ h y}) :=
    ⟨fun y => ⟨y, y.2.1.1, y.2.2⟩, by fun_prop⟩
  let k : C(I, {y // y ∈ V \ K ∧ 0 ≤ h y}) :=
    ⟨fun t => ⟨l t, ⟨(l t).2.1, hl t⟩, (l t).2.2⟩, by fun_prop⟩
  obtain ⟨Φ, h0, h1, h2⟩ := exists_push_level (hV.sdiff hK) (hh.mono sdiff_subset)
    (fun y hy => hreg y hy.1) hZ (isCompact_range k.continuous)
  have hk : k 1 = k 0 := Subtype.ext (by simp [k])
  let G : C(I × I, {y // y ∈ V ∧ 0 ≤ h y}) := j.comp (Φ.comp ((ContinuousMap.id I).prodMap k))
  refine ⟨G (1, 0),
    ⟨⟨fun s => G (s, 0), by fun_prop⟩, Subtype.ext ?_, rfl⟩,
    ⟨⟨fun t => G (1, t), by fun_prop⟩, rfl, Subtype.ext (by simp [G, hk])⟩,
    trans_moved_eq G _ _ _ (fun t => Subtype.ext ?_) (fun t => rfl) (fun s => rfl)
      (fun s => Subtype.ext (by simp [G, hk])),
    fun t => ⟨h2 _ (mem_range_self t), (Φ (1, k t)).2.1.2⟩, fun hx t => h1 t (k 0) ?_⟩
  · show (Φ (0, k 0) : N) = x
    rw [h0]
    simp [k]
  · show (Φ (0, k t) : N) = l t
    rw [h0]
    rfl
  · simpa [k] using hx

include hV hh hreg hZ hemb hi in
/-- **The side without part of the level has the same loops.** -/
theorem bijective_map_diff_level (u : U) : Bijective (FundamentalGroup.map i u) := by
  let hom := hemb.toHomeomorph.trans (Homeomorph.setCongr
    (Set.ext hi : range i = {y : {y // y ∈ V ∧ 0 ≤ h y} | (y : N) ∉ Z}))
  let f : {y // y ∈ V \ Z ∧ 0 ≤ h y} → U := fun y =>
    hom.symm ⟨⟨y, y.2.1.1, y.2.2⟩, y.2.1.2⟩
  have hf : ∀ y, (i (f y) : N) = y := fun y =>
    congrArg (fun z : {z : {y // y ∈ V ∧ 0 ≤ h y} // (z : N) ∉ Z} => (z.1 : N))
      (hom.apply_symm_apply ⟨⟨y, y.2.1.1, y.2.2⟩, y.2.1.2⟩)
  let F : C({y // y ∈ V \ Z ∧ 0 ≤ h y}, U) := ⟨f, hom.symm.continuous.comp (by fun_prop)⟩
  have hiZ : ∀ v, (i v : N) ∉ Z := fun v => (hi _).1 (mem_range_self v)
  have hu : F ⟨i u, ⟨(i u).2.1, hiZ u⟩, (i u).2.2⟩ = u :=
    hemb.injective (Subtype.ext (hf _))
  refine ⟨(injective_iff_map_eq_one _).2 fun g hg => ?_, fun g => ?_⟩
  · induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
    let l₀ : Path (⟨i u, ⟨(i u).2.1, hiZ u⟩, (i u).2.2⟩ : {y // y ∈ V \ Z ∧ 0 ≤ h y})
        ⟨i u, ⟨(i u).2.1, hiZ u⟩, (i u).2.2⟩ :=
      ⟨⟨fun t => ⟨i (l t), ⟨(i (l t)).2.1, hiZ _⟩, (i (l t)).2.2⟩, by fun_prop⟩,
        Subtype.ext (by simp), Subtype.ext (by simp)⟩
    have h0 : (qmk l₀ : FundamentalGroup _ _) = (1 : FundamentalGroup _ _) := by
      refine injective_map_diff_level hV hh hreg hZ _ ?_
      rw [map_one]
      refine Eq.trans ?_ hg
      exact congrArg qmk (Path.ext (funext fun t => Subtype.ext rfl))
    have h2 := congrArg (FundamentalGroup.mapOfEq F hu) h0
    rw [map_one, FundamentalGroup.mapOfEq_apply] at h2
    refine Eq.trans ?_ h2
    refine congrArg qmk (Path.ext (funext fun t => hemb.injective (Subtype.ext ?_)))
    exact (hf (l₀ t)).symm
  · induction g using Path.Homotopic.Quotient.ind with | mk l => ?_
    obtain ⟨x', pb, l', hpb, hl', hpbZ⟩ :=
      exists_moved_loop hV hh hreg hZ isClosed_empty l fun _ => notMem_empty _
    let m : C({y : {y // y ∈ V ∧ 0 ≤ h y} // (y : N) ∉ Z}, U) := ⟨hom.symm, hom.symm.continuous⟩
    have him : ∀ y, i (m y) = y.1 := fun y => congrArg Subtype.val (hom.apply_symm_apply y)
    let p : Path u (m ⟨x', by simpa using (hl' 0).1⟩) :=
      ⟨⟨fun t => m ⟨pb t, hpbZ (hiZ u) t⟩, by fun_prop⟩, hemb.injective (by simp [him]),
        hemb.injective (by simp [him])⟩
    let q : Path (m ⟨x', by simpa using (hl' 0).1⟩) (m ⟨x', by simpa using (hl' 0).1⟩) :=
      ⟨⟨fun t => m ⟨l' t, (hl' t).1⟩, by fun_prop⟩, hemb.injective (by simp [him]),
        hemb.injective (by simp [him])⟩
    refine ⟨FundamentalGroup.fromPath (qmk (p.trans (q.trans p.symm))), ?_⟩
    have h3 := congrArg (fun r => r.trans (qmk pb).symm) hpb
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] at h3
    show qmk ((p.trans (q.trans p.symm)).map i.continuous) = qmk l
    refine Eq.trans ?_ h3.symm
    rw [← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans]
    refine congrArg qmk (Path.ext (funext fun t => ?_))
    simp only [Path.map_coe, comp_apply, Path.trans_apply, Path.symm_apply]
    split_ifs <;> exact him _

end Level

namespace LevelSide

variable {C : ClosedOrientedManifold 2} {P : Set C.carrier} {N : Type} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  (L : LevelSide C P N)

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A loop round a puncture gets away from each compact set of the side, on the surface. -/
theorem exists_loop_notMem_of_near {Y : Type*} [TopologicalSpace Y]
    (e : C(Y, (Pᶜ : Set C.carrier))) {z₀ : Y} {c : FundamentalGroup Y z₀} {p : C.carrier}
    (hp : p ∈ P)
    (hnear : ∀ W ∈ 𝓝 p, ∃ (x : Y) (q : Quotient z₀ x) (l : Path x x),
      (∀ t, (e (l t) : C.carrier) ∈ W) ∧ c⁻¹.toPath.trans q = q.trans (qmk l))
    {K : Set L.side} (hK : IsCompact K) :
    ∃ (x : L.side) (q : Quotient (L.inclusion (e z₀)) x) (l : Path x x),
      (∀ t, l t ∉ K) ∧ (FundamentalGroup.map (L.inclusion.comp e) z₀ c)⁻¹.toPath.trans q =
        q.trans (qmk l) := by
  have hS : IsCompact (Subtype.val '' (L.inclusion ⁻¹' K)) :=
    (L.isClosedEmbedding_inclusion.isCompact_preimage hK).image continuous_subtype_val
  obtain ⟨x, q, l, hl, hq⟩ := hnear _ (hS.isClosed.isOpen_compl.mem_nhds
    fun ⟨y, _, hy⟩ => y.2 (hy.symm ▸ hp))
  refine ⟨_, q.map (L.inclusion.comp e), l.map (L.inclusion.comp e).continuous,
    fun t ht => hl t ⟨e (l t), ht, rfl⟩, ?_⟩
  rw [← map_inv, Path.Homotopic.Quotient.mk_map]
  refine Eq.trans ?_ ((congrArg (fun r => r.map (L.inclusion.comp e)) hq).trans
    (quotient_map_trans _ _ _))
  exact (quotient_map_trans _ _ _).symm

variable [SigmaCompactSpace N] [ConnectedSpace C.carrier] {V : Set N}
  {h : N → ℝ} (hV : IsOpen V) (hh : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ h V)
  (hreg : ∀ y ∈ V, h y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0) {Z : Set N}
  (hZ : ∀ y ∈ Z, h y = 0) (i : C(L.side, {y // y ∈ V ∧ 0 ≤ h y}))
  (hival : ∀ y, (i y : N) = y) (hi : ∀ y, y ∈ range i ↔ (y : N) ∉ Z)

include hV hh hreg hZ hival hi in
/-- **The tree of a disc at one component.**  When the surface is not injective in the side, a disc
gives the group a tree with free edges in which the surface fixes no vertex, while an element
fixes one if it is a loop in the whole side that gets away from compact sets of this one. -/
theorem exists_componentTree (x₀ : (Pᶜ : Set C.carrier))
    (hker : ¬ Injective (FundamentalGroup.map L.inclusion x₀))
    (hpunct : ∀ p ∈ P, ∀ W ∈ 𝓝 p, ∃ (x : (Pᶜ : Set C.carrier)) (l : Path x x),
      (∀ t, (l t : C.carrier) ∈ W) ∧
        ¬ (l.map L.inclusion.continuous).Homotopic (Path.refl (L.inclusion x))) :
    ∃ (W : Type) (_ : MulAction (FundamentalGroup L.side (L.inclusion x₀)) W) (T : SimpleGraph W),
      TreeAction.IsFreeOnEdges (FundamentalGroup L.side (L.inclusion x₀)) T ∧
      (∀ w : W, ∃ g ∈ (FundamentalGroup.map L.inclusion x₀).range, g • w ≠ w) ∧
      ∀ c : FundamentalGroup L.side (L.inclusion x₀),
        (∀ K : Set L.side, IsCompact K →
          ∃ (x : {y // y ∈ V ∧ 0 ≤ h y}) (q : Quotient (i (L.inclusion x₀)) x) (l : Path x x),
            (∀ t, ∀ y ∈ K, (l t : N) ≠ y) ∧
              (FundamentalGroup.map i (L.inclusion x₀) c)⁻¹.toPath.trans q = q.trans (qmk l)) →
        ∃ w : W, c • w = w := by
  obtain ⟨C₂, D₂, hD₂, hsc, hDs, hcol, hrim, hmov⟩ := L.exists_disc_moving x₀ hker hpunct
  have := L.pathConnectedSpace
  have := L.locallyPathConnectedSpace
  have hT := isFreeOnEdges_graph C₂ L.exists_nhds_loops_nullhomotopic (x₀ := L.inclusion x₀)
  refine ⟨_, inferInstance, _, hT, hmov, fun c hc => ?_⟩
  obtain ⟨x, q, l, hl, hq⟩ := hc C₂.surface C₂.isCompact
  have hclosed : IsClosed (Subtype.val '' C₂.surface : Set N) :=
    (C₂.isCompact.image continuous_subtype_val).isClosed
  obtain ⟨x', pb, l', hpb, hl', -⟩ := exists_moved_loop hV hh hreg hZ hclosed l
    fun t ⟨y, hy, hyt⟩ => hl t y hy hyt.symm
  have hemb : IsEmbedding i := IsEmbedding.of_comp i.continuous continuous_subtype_val
    ((funext hival : Subtype.val ∘ i = Subtype.val).symm ▸ IsEmbedding.subtypeVal)
  obtain ⟨y', hy'⟩ := (hi x').2 (by simpa using (hl' 0).1)
  let hom := hemb.toHomeomorph.trans (Homeomorph.setCongr
    (Set.ext hi : range i = {y : {y // y ∈ V ∧ 0 ≤ h y} | (y : N) ∉ Z}))
  have him : ∀ z, i (hom.symm z) = z.1 := fun z => congrArg Subtype.val (hom.apply_symm_apply z)
  let k : Path y' y' :=
    ⟨⟨fun t => hom.symm ⟨l' t, (hl' t).1⟩, by fun_prop⟩,
      hemb.injective (by simp [him, hy']), hemb.injective (by simp [him, hy'])⟩
  have hkC : ∀ t, k t ∈ C₂.surfaceᶜ := fun t ht => (hl' t).2
    ⟨k t, ht, (hival _).symm.trans (congrArg Subtype.val (him _))⟩
  have hy'C : y' ∈ C₂.surfaceᶜ := k.source ▸ hkC 0
  -- a path of the smaller side over the moved one
  let r := qmk (PathConnectedSpace.somePath (L.inclusion x₀) y')
  obtain ⟨b, hb⟩ := (bijective_map_diff_level hV hh hreg hZ i hemb hi (L.inclusion x₀)).2
    (FundamentalGroup.fromPath ((q.trans ((qmk pb).cast rfl hy')).trans (r.map i).symm))
  let q' := b.toPath.trans r
  have hq' : q'.map i = q.trans ((qmk pb).cast rfl hy') := by
    rw [quotient_map_trans]
    refine (congrArg (fun z => Path.Homotopic.Quotient.trans z (r.map i)) hb).trans ?_
    show ((q.trans _).trans (r.map i).symm).trans (r.map i) = _
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have hk : (qmk k).map i = (qmk l').cast hy' hy' := by
    rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]
    exact congrArg qmk (Path.ext (funext fun t => him _))
  have hcast : (qmk l).trans ((qmk pb).cast rfl hy') =
      ((qmk pb).cast rfl hy').trans ((qmk l').cast hy' hy') := by
    subst hy'
    exact hpb
  have key : (q'.trans (qmk k)).trans q'.symm = c⁻¹.toPath := by
    refine (bijective_map_diff_level hV hh hreg hZ i hemb hi (L.inclusion x₀)).1
      (a₁ := FundamentalGroup.fromPath ((q'.trans (qmk k)).trans q'.symm)) (a₂ := c⁻¹) ?_
    rw [map_inv]
    show ((q'.trans (qmk k)).trans q'.symm).map i = _
    rw [quotient_map_trans, quotient_map_trans, quotient_map_symm, hq', hk,
      Path.Homotopic.Quotient.trans_assoc q, ← hcast, ← Path.Homotopic.Quotient.trans_assoc q, ← hq]
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
  refine ⟨Piece.of hy'C q', ?_⟩
  rw [Piece.smul_of, ← key, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  exact Piece.of_trans hy'C hy'C q' k hkC

end LevelSide

end CyclicSurgery

end
