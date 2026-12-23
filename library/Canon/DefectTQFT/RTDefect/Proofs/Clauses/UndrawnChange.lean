/-
Defect cobordisms that differ only in walls which are not drawn.
-/
import Canon.DefectTQFT.Proofs.RTDefect.Clauses.Essential
import Canon.DefectTQFT.RTDefect.Proofs.Classes.Mixed
import Canon.DefectTQFT.RTDefect.Proofs.Value.Laws
import Canon.Lemmas.FieldTheoryResults.RTDefect.SameWalls
import Canon.Lemmas.FieldTheoryResults.RTDefect.UnderlyingIso

/-!
# Cobordisms that differ only in undrawn walls

Deleting a wall, or replacing a slab between two walls by one wall, changes the labels of a
triangulation and nothing else.  So the manifolds of the two cobordisms are homeomorphic relative
to the ends, with orientations, by a map that keeps the values of any function of labels which
does not tell the exchanged labels apart and carries the walls of all other labels, read with
external collars.

## Main definitions and results

* `FieldTheoryResults.RTDefect.IsUndrawnChange`: such a pair of homeomorphisms.
* `FieldTheoryResults.RTDefect.IsUndrawnChange.isCarried_roomPattern`: it carries the drawn walls.
* `FieldTheoryResults.RTDefect.exists_isUndrawnChange_of_isWallDeletion`,
  `FieldTheoryResults.RTDefect.exists_isUndrawnChange_of_isSlabReplacement`.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory BordismB
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open scoped Manifold

noncomputable section

universe w b v u

namespace FieldTheoryResults.RTDefect

variable {D : DefectData.{w} 3} {S S' : DefectSurface D} {M M' : DefectCobordism S S'}
  {β : Type b} {f : (Σ i, D.Label i) → β} {U : Set (D.Label 2)}

/-- The homeomorphism `g` carries room to room and is, read through the collapses, `h`, which
keeps the values of `f` and the walls with labels outside `U`, with their front sides; both fix
the ends and `g` preserves orientation. -/
structure IsUndrawnChange (f : (Σ i, D.Label i) → β) (U : Set (D.Label 2))
    (g h : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier) : Prop where
  isOrientedRelEnds : IsOrientedRelEnds g
  apply_inCollar : ∀ q, q.1.1 0 ≤ 1 → g (M.toBordismB.inCollar q) = M'.toBordismB.inCollar q
  apply_outCollar : ∀ q, q.1.1 0 ≤ 1 → g (M.toBordismB.outCollar q) = M'.toBordismB.outCollar q
  endCollapse_eq : ∀ x, endCollapse M'.toBordismB (g x) = h (endCollapse M.toBordismB x)
  apply_inEnd : ∀ y, h (M.toBordismB.inEnd y) = M'.toBordismB.inEnd y
  apply_outEnd : ∀ y, h (M.toBordismB.outEnd y) = M'.toBordismB.outEnd y
  map_labelAt : ∀ x, (M'.shape.complex.labelAt ((bordismSpace M').symm (h x))).map f =
    (M.shape.complex.labelAt ((bordismSpace M).symm x)).map f
  labelAt_iff : ∀ x, ∀ y ∉ U,
    M'.shape.collaredBordism.complex.labelAt ((collaredSpace M').symm (h x)) = some ⟨2, y⟩ ↔
      M.shape.collaredBordism.complex.labelAt ((collaredSpace M).symm x) = some ⟨2, y⟩
  eventually_mem_frontSet : ∀ x, ∀ y ∉ U,
    M.shape.collaredBordism.complex.labelAt ((collaredSpace M).symm x) = some ⟨2, y⟩ →
      x ∈ (𝓡∂ (2 + 1)).interior M.toBordismB.carrier →
        ∀ᶠ z in 𝓝 x, (collaredSpace M').symm (h z) ∈ frontSet M'.shape.collaredBordism.complex ↔
          (collaredSpace M).symm z ∈ frontSet M.shape.collaredBordism.complex

/-- **The drawn walls are carried.** -/
theorem IsUndrawnChange.isCarried_roomPattern {g h : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier}
    (hg : IsUndrawnChange f U g h) {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} (hD : HasTwoSidedWalls D)
    (hM : HasNoLowerStrata M.shape.complex) (hM' : HasNoLowerStrata M'.shape.complex)
    (col : D.Label 2 → Option (WallAlgebra θ)) (hcol : ∀ y ∈ U, col y = none) :
    (roomPattern M col).IsCarried g (roomPattern M' col) := by
  have hU : ∀ {y A}, col y = some A → y ∉ U := fun hA hy => by rw [hcol _ hy] at hA; simp at hA
  have hsupp : ∀ x, h x ∈ (cobordismPattern M' col).support ↔
      x ∈ (cobordismPattern M col).support := fun x =>
    exists_congr fun y => exists_congr fun A =>
      and_congr_left fun hA => hg.labelAt_iff x y (hU hA)
  refine FieldTheoryResults.RTDefect.isCarried_roomPattern hD hM hM' g h hg.apply_inCollar
    hg.apply_outCollar hg.endCollapse_eq hsupp (fun x hx hxi => ?_) fun x hx => ?_
  · obtain ⟨y, A, hy, hA⟩ := id hx
    filter_upwards [eventually_mem_front_cobordismPattern hD hM hx hxi,
      h.continuous.continuousAt.eventually (eventually_mem_front_cobordismPattern hD hM'
        ((hsupp x).2 hx) (mem_interior_of_fixes_ends h.injective hg.apply_inEnd hg.apply_outEnd hxi)),
      hg.eventually_mem_frontSet x y (hU hA) hy hxi] with z h₁ h₂ h₃
    rw [h₁, h₂]
    exact h₃
  · obtain ⟨y, A, hy, hA⟩ := x.2
    exact Option.some_inj.1 <| (colour_complexPattern (h := collaredSpace M') ⟨_, hx⟩
      ((hg.labelAt_iff x.1 y (hU hA)).2 hy)).symm.trans
        (colour_complexPattern (h := collaredSpace M) x hy)

/-- A complex isomorphic to one without lower strata has none. -/
theorem hasNoLowerStrata_of_iso {c : ℕ} {K K' : StratifiedComplex D.Label c} (e : Iso K K')
    (h : HasNoLowerStrata K) : HasNoLowerStrata K' := by
  intro s x hs
  obtain ⟨a, ha⟩ := exists_support_eq (mem_faces.2 (by rw [hs]; rfl) : s ∈ K'.faces)
  have := e.symm.labelAt_eq a
  rw [labelAt, labelAt, ha, hs] at this
  exact h _ _ this

variable {P : DefectBordism S.shape S'.shape} (e : Iso M.shape.complex P.collaredBordism.complex)

/-- An interior point goes to a point with a wall vertex under an isomorphism relative to the
ends, when it lies on a wall. -/
theorem exists_isWallVertex_of_iso (hD : HasTwoSidedWalls D)
    (hM : HasNoLowerStrata M.shape.complex)
    (hi : e.Fixes S.shape.complex.faces M.shape.inMap P.collaredBordism.inMap)
    (ho : e.Fixes S'.shape.complex.faces M.shape.outMap P.collaredBordism.outMap)
    {x : M.toBordismB.carrier} (hx : x ∈ (𝓡∂ (2 + 1)).interior M.toBordismB.carrier)
    {y : D.Label 2} (hy : M.shape.complex.labelAt ((bordismSpace M).symm x) = some ⟨2, y⟩) :
    ∃ v, 0 < (e.toHomeomorph ((bordismSpace M).symm x)).1 v ∧
      IsWallVertex P.collaredBordism.complex v := by
  have hb := Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hx
  refine exists_isWallVertex_collaredBordism P (hasNoLowerStrata_of_iso e hM) hD
    ((e.labelAt_eq _).trans hy) (fun t ht hq => hb ?_) fun t ht hq => hb ?_
  · obtain ⟨z, hz⟩ := exists_markPoint_eq_of_fixes hi.symm P.collaredBordism.injOn_in ht hq
    rw [M.toBordismB.boundary_eq]
    refine Or.inl ⟨(Manifold.halfLineMk 0, surfaceSpace S z), by simp [Manifold.halfLineMk], ?_⟩
    refine ((bordismSpace_inPoint M z).symm.trans (congrArg (bordismSpace M) (Subtype.ext ?_))).trans
      ((bordismSpace M).apply_symm_apply x)
    exact hz.trans (congrArg Subtype.val (e.toHomeomorph.symm_apply_apply _))
  · obtain ⟨z, hz⟩ := exists_markPoint_eq_of_fixes ho.symm P.collaredBordism.injOn_out ht hq
    rw [M.toBordismB.boundary_eq]
    refine Or.inr ⟨(Manifold.halfLineMk 0, surfaceSpace S' z), by simp [Manifold.halfLineMk], ?_⟩
    refine ((bordismSpace_outPoint M z).symm.trans (congrArg (bordismSpace M) (Subtype.ext ?_))).trans
      ((bordismSpace M).apply_symm_apply x)
    exact hz.trans (congrArg Subtype.val (e.toHomeomorph.symm_apply_apply _))

/-- A bordism equivalent to that of a cobordism is, collared, isomorphic to it relative to the
ends. -/
theorem exists_iso_collaredBordism (he : M.shape.Equivalent P) :
    ∃ e : Iso M.shape.complex P.collaredBordism.complex,
      e.Fixes S.shape.complex.faces M.shape.inMap P.collaredBordism.inMap ∧
        e.Fixes S'.shape.complex.faces M.shape.outMap P.collaredBordism.outMap :=
  (DefectBordism.equivalent_iff_isoRelEnds.1 he).trans (DefectBordism.isoRelEnds_collared P).symm

/-- An interior point on a wall has a wall vertex in the collared complex. -/
theorem exists_isWallVertex_of_labelAt (hD : HasTwoSidedWalls D) {M : DefectCobordism S S'}
    (hM : HasNoLowerStrata M.shape.complex) {x : M.toBordismB.carrier} {y : D.Label 2}
    (hy : M.shape.collaredBordism.complex.labelAt ((collaredSpace M).symm x) = some ⟨2, y⟩)
    (hx : x ∈ (𝓡∂ (2 + 1)).interior M.toBordismB.carrier) :
    ∃ v, 0 < ((collaredSpace M).symm x).1 v ∧
      IsWallVertex M.shape.collaredBordism.complex v := by
  obtain ⟨v, hv, hw⟩ := exists_isWallVertex_of_iso (P := M.shape) (collarIso M).symm hD hM
    (DefectBordism.isoRelEnds_collared M.shape).choose_spec.1.symm
    (DefectBordism.isoRelEnds_collared M.shape).choose_spec.2.symm hx
    ((labelAt_collaredSpace M x).symm.trans hy)
  exact ⟨v, hv, hw⟩

/-- **Bordisms that differ only in undrawn walls have homeomorphic manifolds.** -/
theorem exists_isUndrawnChange_of_isSameOff (hD : HasTwoSidedWalls D)
    (hM : HasNoLowerStrata M.shape.complex) (hM' : HasNoLowerStrata M'.shape.complex)
    {P P' : DefectBordism S.shape S'.shape} (he : M.shape.Equivalent P)
    (he' : M'.shape.Equivalent P') (hs : IsSameOff f U P.complex P'.complex)
    (hin : P'.inMap = P.inMap) (hout : P'.outMap = P.outMap) :
    ∃ g h : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier, IsUndrawnChange f U g h := by
  have hK : IsSameOff f U P.collaredBordism.complex P'.collaredBordism.complex :=
    hs.collaredBordism hin hout
  obtain ⟨e, hei, heo⟩ := exists_iso_collaredBordism he
  obtain ⟨e', hei', heo'⟩ := exists_iso_collaredBordism he'
  let h : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier := (bordismSpace M).symm.trans
    (e.toHomeomorph.trans (hK.space.trans (e'.toHomeomorph.symm.trans (bordismSpace M'))))
  have hh : ∀ x, e'.toHomeomorph ((bordismSpace M').symm (h x)) =
      hK.space (e.toHomeomorph ((bordismSpace M).symm x)) := fun x => by simp [h]
  have hlab : ∀ x, M'.shape.complex.labelAt ((bordismSpace M').symm (h x)) =
      P'.collaredBordism.complex.labelAt
        (hK.space (e.toHomeomorph ((bordismSpace M).symm x))) := fun x =>
    (e'.labelAt_eq _).symm.trans (congrArg _ (hh x))
  have hi : ∀ y, h (M.toBordismB.inEnd y) = M'.toBordismB.inEnd y := fun y => by
    obtain ⟨z, rfl⟩ := (surfaceSpace S).surjective y
    rw [← bordismSpace_inPoint, ← bordismSpace_inPoint]
    refine (bordismSpace M').symm.injective (e'.toHomeomorph.injective ?_)
    rw [hh, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
    refine ((congrArg hK.space (iso_markedPoint e hei M.shape.injOn_in
      (fun _ hs => Prebordism.image_in_mem_faces M.shape.hasEnds hs) P.collaredBordism.injOn_in
      (fun _ hs => Prebordism.image_in_mem_faces P.collaredBordism.hasEnds hs) z)).trans ?_).trans
      (iso_markedPoint e' hei' M'.shape.injOn_in
        (fun _ hs => Prebordism.image_in_mem_faces M'.shape.hasEnds hs) P'.collaredBordism.injOn_in
        (fun _ hs => Prebordism.image_in_mem_faces P'.collaredBordism.hasEnds hs) z).symm
    exact Subtype.ext (by show markPoint _ _ _ = markPoint _ _ _; rw [inMap_collaredBordism, inMap_collaredBordism])
  have ho : ∀ y, h (M.toBordismB.outEnd y) = M'.toBordismB.outEnd y := fun y => by
    obtain ⟨z, rfl⟩ := (surfaceSpace S').surjective y
    rw [← bordismSpace_outPoint, ← bordismSpace_outPoint]
    refine (bordismSpace M').symm.injective (e'.toHomeomorph.injective ?_)
    rw [hh, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
    refine ((congrArg hK.space (iso_markedPoint e heo M.shape.injOn_out
      (fun _ hs => Prebordism.image_out_mem_faces M.shape.hasEnds hs) P.collaredBordism.injOn_out
      (fun _ hs => Prebordism.image_out_mem_faces P.collaredBordism.hasEnds hs) z)).trans ?_).trans
      (iso_markedPoint e' heo' M'.shape.injOn_out
        (fun _ hs => Prebordism.image_out_mem_faces M'.shape.hasEnds hs) P'.collaredBordism.injOn_out
        (fun _ hs => Prebordism.image_out_mem_faces P'.collaredBordism.hasEnds hs) z).symm
    exact Subtype.ext (by show markPoint _ _ _ = markPoint _ _ _; rw [outMap_collaredBordism, outMap_collaredBordism])
  obtain ⟨E, hE⟩ := exists_iso_of_eq hK.underlying_eq.symm
  have hp : ∀ x, ∃ y ∈ connectedComponent x, (𝓡∂ (2 + 1)).IsInteriorPoint y ∧
      MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) h y ∧
        M.toBordismB.orientation.PreservesAt M'.toBordismB.orientation h y := by
    refine exists_preservesAt_of_iso (by simp) (isRealisation_underlying M.isRealisation)
      (isRealisation_underlying M'.isRealisation)
      ((isoUnderlying e).trans (E.trans (isoUnderlying e').symm)) h fun z x y hx hy => ?_
    let z₀ : M.shape.complex.Space := ⟨z.1, points_underlying M.shape.complex ▸ z.2⟩
    have hv : (((isoUnderlying e).trans (E.trans (isoUnderlying e').symm)).toHomeomorph z).1 =
        (e'.toHomeomorph.symm (hK.space (e.toHomeomorph z₀))).1 :=
      congrArg (fun p => (e'.toHomeomorph.symm p).1) (Subtype.ext (hE _) :
        (⟨(E.toHomeomorph ((isoUnderlying e).toHomeomorph z)).1, _⟩ :
          P'.collaredBordism.complex.Space) = hK.space (e.toHomeomorph z₀))
    rw [← realise_eq M.isRealisation z₀ x hx, ← realise_eq M'.isRealisation _ y
      (fun j => (hy j).trans (congrFun hv _))]
    show bordismSpace M' (e'.toHomeomorph.symm (hK.space (e.toHomeomorph
      ((bordismSpace M).symm (bordismSpace M z₀))))) = _
    rw [Homeomorph.symm_apply_apply]
    rfl
  obtain ⟨g, hgi, hgo, hsq, hgc⟩ := exists_homeomorph_rooms h hi ho
  refine ⟨g, h, ⟨?_, hgi, hgo, hgc, hi, ho, fun x => ?_, fun x y hy => ?_, ?_⟩⟩
  · exact {
      apply_inEnd := fun x => hgi (Manifold.halfLineMk 0, x) (by simp [Manifold.halfLineMk])
      apply_outEnd := fun x => hgo (Manifold.halfLineMk 0, x) (by simp [Manifold.halfLineMk])
      preservesAt := exists_preservesAt_rooms h g hi ho hgi hgo hsq hp }
  · rw [hlab, hK.map_labelAt, e.labelAt_eq]
  · rw [labelAt_collaredSpace, labelAt_collaredSpace, hlab, hK.labelAt_iff hy, e.labelAt_eq]
  · intro x y hy hxy hxi
    have hxy' : M.shape.complex.labelAt ((bordismSpace M).symm x) = some ⟨2, y⟩ :=
      (labelAt_collaredSpace M x).symm.trans hxy
    have hy' : M'.shape.complex.labelAt ((bordismSpace M').symm (h x)) = some ⟨2, y⟩ := by
      rw [hlab, hK.labelAt_iff hy, e.labelAt_eq, hxy']
    have hxi' := mem_interior_of_fixes_ends h.injective hi ho hxi
    have hc : ∀ {N : DefectCobordism S S'} {K : StratifiedComplex D.Label 0}
        (i : Iso N.shape.complex K) (z : N.toBordismB.carrier),
        ((collarIso N).trans i).toHomeomorph ((collaredSpace N).symm z) =
          i.toHomeomorph ((bordismSpace N).symm z) := fun {N K} i z =>
      congrArg i.toHomeomorph ((collarIso N).toHomeomorph.apply_symm_apply _)
    have hw := exists_isWallVertex_of_iso e hD hM hei heo hxi hxy'
    have hw' := exists_isWallVertex_of_iso e' hD hM' hei' heo' hxi' hy'
    have hyx : M'.shape.collaredBordism.complex.labelAt ((collaredSpace M').symm (h x)) =
        some ⟨2, y⟩ := (labelAt_collaredSpace M' (h x)).trans hy'
    have h₁ := eventually_mem_frontSet_iso zero_le_one ((collarIso M).trans e) hxy
      (exists_isWallVertex_of_labelAt hD hM hxy hxi) (by rw [hc]; exact hw)
    have h₂ := eventually_mem_frontSet_iso zero_le_one ((collarIso M').trans e') hyx
      (exists_isWallVertex_of_labelAt hD hM' hyx hxi') (by rw [hc]; exact hw')
    have h₃ := hK.eventually_mem_frontSet zero_le_one hy ((e.labelAt_eq _).trans hxy') hw
      (by rw [hh] at hw'; exact hw')
    filter_upwards [(collaredSpace M).symm.continuous.continuousAt.eventually h₁,
      ((collaredSpace M').symm.continuous.comp h.continuous).continuousAt.eventually h₂,
      (e.toHomeomorph.continuous.comp (bordismSpace M).symm.continuous).continuousAt.eventually h₃]
      with z z₁ z₂ z₃
    simp only [Function.comp_apply] at z₂
    rw [hc] at z₁ z₂
    rw [← z₁, ← z₂]
    show _ ∈ frontSet _ ↔ _
    rw [hh]
    exact z₃

/-- The label, if it is that of a wall outside `U`. -/
def drawnLabel (U : Set (D.Label 2)) : (Σ i, D.Label i) → Option (Σ i, D.Label i) := fun l =>
  open Classical in if ∃ y ∉ U, l = ⟨2, y⟩ then some l else none

/-- Bordisms with the same values of the drawn labels differ only in undrawn walls. -/
theorem isSameOff_of_isSameUnder {P P' : DefectBordism S.shape S'.shape} {r : D.Label 3}
    (h : IsSameUnder (fun l => (f l, drawnLabel U l)) (f ⟨3, r⟩, none) P P') :
    IsSameOff f U P.complex P'.complex := by
  classical
  have hd : ∀ {o : Option (Σ i, D.Label i)} {y}, y ∉ U →
      (o.map (fun l => (f l, drawnLabel U l)) = some (f ⟨2, y⟩, some ⟨2, y⟩) ↔
        o = some ⟨2, y⟩) := fun {o y} hy => by
    rcases o with _ | l
    · simp
    · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, drawnLabel]
      constructor
      · rintro ⟨-, hl⟩
        split_ifs at hl
        exact Option.some.inj hl
      · rintro rfl
        exact ⟨rfl, if_pos ⟨y, hy, rfl⟩⟩
  refine ⟨fun s => ?_, fun s y hy => ?_, fun s hs hc => h.orient_eq s ?_⟩
  · have := congrArg (Option.map Prod.fst) (h.map_label s)
    simpa [Option.map_map, Function.comp_def] using this
  · rw [← hd hy, h.map_label, hd hy]
  · rcases hc with hc | ⟨y, hy, hl⟩
    · exact Or.inl hc
    · refine Or.inr ?_
      rw [hl, Option.map_some, drawnLabel, if_pos ⟨y, hy, rfl⟩]
      simp

/-- A region shows no label. -/
theorem drawnLabel_region (U : Set (D.Label 2)) (r : D.Label 3) :
    drawnLabel U ⟨3, r⟩ = none :=
  if_neg (by simp)

/-- An undrawn wall shows no label. -/
theorem drawnLabel_of_mem {x : D.Label 2} (hx : x ∈ U) : drawnLabel U ⟨2, x⟩ = none := by
  classical
  exact if_neg fun ⟨y, hy, e⟩ => hy (eq_of_heq (Sigma.mk.inj_iff.1 e).2 ▸ hx)

/-- **Deleting an undrawn wall**: a homeomorphism relative to the ends keeps the values of `f` and
carries all other walls. -/
theorem exists_isUndrawnChange_of_isWallDeletion (hD : HasTwoSidedWalls D)
    (hM : HasNoLowerStrata M.shape.complex) (hM' : HasNoLowerStrata M'.shape.complex)
    (f : (Σ i, D.Label i) → β) {x : D.Label 2} {r : D.Label 3} (hx : f ⟨2, x⟩ = f ⟨3, r⟩)
    (hd : IsWallDeletion M.shape M'.shape x r) :
    ∃ g h : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier, IsUndrawnChange f {x} g h := by
  obtain ⟨P, P', hP, hP', hs⟩ := exists_isSameUnder_of_isWallDeletion
    (fun l => (f l, drawnLabel {x} l))
    (by simp [hx, drawnLabel_region, drawnLabel_of_mem]) hd
  simp only [drawnLabel_region] at hs
  exact exists_isUndrawnChange_of_isSameOff hD hM hM' hP hP' (isSameOff_of_isSameUnder hs)
    hs.inMap_eq hs.outMap_eq

/-- **Replacing a slab between undrawn walls by an undrawn wall**: a homeomorphism relative to the
ends keeps the values of `f` and carries all other walls. -/
theorem exists_isUndrawnChange_of_isSlabReplacement (hD : HasTwoSidedWalls D)
    (hM : HasNoLowerStrata M.shape.complex) (hM' : HasNoLowerStrata M'.shape.complex)
    (f : (Σ i, D.Label i) → β) {x y z : D.Label 2} {r q : D.Label 3} {χ : ℤ}
    (hx : f ⟨2, x⟩ = f ⟨3, r⟩) (hy : f ⟨2, y⟩ = f ⟨3, r⟩) (hz : f ⟨2, z⟩ = f ⟨3, r⟩)
    (hq : f ⟨3, q⟩ = f ⟨3, r⟩) (hs : IsSlabReplacement M.shape M'.shape x y z r q χ) :
    ∃ g h : M.toBordismB.carrier ≃ₜ M'.toBordismB.carrier, IsUndrawnChange f {x, y, z} g h := by
  obtain ⟨P, P', hP, hP', hs⟩ := exists_isSameUnder_of_isSlabReplacement
    (fun l => (f l, drawnLabel {x, y, z} l))
    (by simp [hx, drawnLabel_region, drawnLabel_of_mem])
    (by simp [hy, drawnLabel_region, drawnLabel_of_mem])
    (by simp [hz, drawnLabel_region, drawnLabel_of_mem])
    (by simp [hq, drawnLabel_region]) hs
  simp only [drawnLabel_region] at hs
  exact exists_isUndrawnChange_of_isSameOff hD hM hM' hP hP' (isSameOff_of_isSameUnder hs)
    hs.inMap_eq hs.outMap_eq

end FieldTheoryResults.RTDefect

end
