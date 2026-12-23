/-
The walls of a composite of defect cobordisms and those of its factors.
-/
import Canon.DefectTQFT.RTDefect.Proofs.LocalModels.RoomPattern
import Canon.DefectTQFT.RTDefect.Proofs.Realisation.CompositeRooms
import Canon.DefectTQFT.RTDefect.Proofs.Realisation.RoomCarry
import Canon.Lemmas.FieldTheoryResults.RTDefect.Proofs.WallTransfer

/-!
# The walls of a composite

When the decorated bordism of a defect cobordism is the composite of those of two others and its
manifold a gluing of theirs, one homeomorphism fixing the ends shows, for every colouring, the
walls of the composite on the glued manifold, where the two maps of the gluing carry those of the
factors with their strata.

## Main definitions and results

* `FieldTheoryResults.RTDefect.pullPattern`: walls seen through a homeomorphism.
* `FieldTheoryResults.RTDefect.eventually_mem_front_half`: the front side in a half of a composite.
* `FieldTheoryResults.RTDefect.IsCompositeModel.isWallBordism_pullPattern`,
  `FieldTheoryResults.RTDefect.IsCompositeModel.isCarried_left`,
  `FieldTheoryResults.RTDefect.IsCompositeModel.isCarried_right`: the walls on the gluing.
* `FieldTheoryResults.RTDefect.IsCompositeModel.labelAt_left`,
  `FieldTheoryResults.RTDefect.IsCompositeModel.labelAt_right`: the strata.
-/

open Set Filter Topology Function CategoryTheory MonoidalCategory BordismPresentation
open DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.RTDefect
open scoped Manifold

noncomputable section

universe w v u

namespace FieldTheoryResults.RTDefect

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

section Pull

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Walls seen through a homeomorphism. -/
def pullPattern (e : X ≃ₜ Y) (W : WallPattern θ Y) : WallPattern θ X where
  support := e ⁻¹' W.support
  front := e ⁻¹' W.front
  colour x := W.colour ⟨e x, x.2⟩

/-- Walls seen through a homeomorphism are carried by it. -/
theorem isCarried_pullPattern (e : X ≃ₜ Y) (W : WallPattern θ Y) :
    (pullPattern e W).IsCarried e W :=
  ⟨fun _ => Iff.rfl, fun _ _ => Eventually.of_forall fun _ => Iff.rfl, fun _ => rfl⟩

/-- Walls seen through a homeomorphism are tame where the walls are. -/
theorem isTameOn_pullPattern (e : X ≃ₜ Y) {W : WallPattern θ Y} {n : ℕ} [NeZero n] {U : Set Y}
    {U' : Set X} (h : W.IsTameOn n U) (hU : MapsTo e U' U) : (pullPattern e W).IsTameOn n U' where
  isClosed := h.isClosed.preimage e.continuous
  exists_chart x hx := by
    obtain ⟨φ, hxφ, hφ⟩ := h.exists_chart (e x) ⟨hx.1, hU hx.2⟩
    exact ⟨e.toOpenPartialHomeomorph.trans φ, ⟨mem_univ _, hxφ⟩, fun y hy => hφ _ hy.2⟩
  eventually_colour_eq x :=
    (((e.continuous.comp continuous_subtype_val).subtype_mk fun y => y.2 :
      Continuous fun y : (pullPattern e W).support => (⟨e y.1, y.2⟩ : W.support)).tendsto
        x).eventually (h.eventually_colour_eq ⟨e x, x.2⟩)

end Pull

/-- A homeomorphism that fixes the ends of a bordism keeps its interior. -/
theorem apply_mem_interior {P Q : BordismB.ClosedOrientedManifold 2} {V : BordismB P Q}
    (e : V.carrier ≃ₜ V.carrier) (hi : ∀ y, e (V.inEnd y) = V.inEnd y)
    (ho : ∀ y, e (V.outEnd y) = V.outEnd y) {x : V.carrier}
    (hx : x ∈ (𝓡∂ (2 + 1)).interior V.carrier) : e x ∈ (𝓡∂ (2 + 1)).interior V.carrier := by
  rw [← ModelWithCorners.compl_boundary] at hx ⊢
  refine fun hb => hx ?_
  rw [V.boundary_eq] at hb ⊢
  rcases hb with ⟨⟨t, p⟩, ht, hp⟩ | ⟨⟨t, p⟩, ht, hp⟩
  · have h0 : t = Manifold.halfLineMk 0 := Manifold.halfLine_ext
      ((show Manifold.halfLineCoord t = 0 from ht).trans
        (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
    refine Or.inl ⟨(t, p), ht, e.injective ?_⟩
    rw [← hp, h0]
    exact hi p
  · have h0 : t = Manifold.halfLineMk 0 := Manifold.halfLine_ext
      ((show Manifold.halfLineCoord t = 0 from ht).trans
        (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
    refine Or.inr ⟨(t, p), ht, e.injective ?_⟩
    rw [← hp, h0]
    exact ho p

variable {D : DefectData.{w} 3} {S S' S'' T T' : DefectSurface D}
  {col : D.Label 2 → Option (WallAlgebra θ)}

/-- An interior point of a wall of a defect cobordism has a wall vertex off the ends of the
collared bordism. -/
theorem exists_isWallVertex_offEnds (hD : HasTwoSidedWalls D) {M : DefectCobordism S S'}
    (hM : HasNoLowerStrata M.shape.complex) {p : M.shape.collaredBordism.complex.Space}
    {y : D.Label 2} (hy : M.shape.collaredBordism.complex.labelAt p = some ⟨2, y⟩)
    (hi : collaredSpace M p ∈ (𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier) :
    ∃ v, 0 < p.1 v ∧ IsWallVertex M.shape.collaredBordism.complex v ∧
      v ∈ M.shape.collaredBordism.complex.vertices ∧
      v ∉ M.shape.collaredBordism.inMap '' S.shape.complex.vertices ∧
      v ∉ M.shape.collaredBordism.outMap '' S'.shape.complex.vertices := by
  by_contra hno
  have hall : ∀ v ∈ M.shape.collaredBordism.complex.support p.1,
      v ∈ M.shape.collaredBordism.inMap '' S.shape.complex.vertices ∪
        M.shape.collaredBordism.outMap '' S'.shape.complex.vertices := fun v hv => by
    by_contra h'
    have hv' := mem_vertices_of_mem p.2.2.2.1 hv
    exact hno ⟨v, (p.2.1 v).lt_of_ne' ((ne_zero_iff_mem_support p v).2 hv),
      isWallVertex_of_isModelledAt (by norm_num) M.shape.collaredBordism.frontier
        (hasNoLowerStrata_collared M hM) hD hy hv
        (M.shape.collaredBordism.isModelled v hv' (fun h => h' (Or.inl h)) fun h => h' (Or.inr h)),
      hv', fun h => h' (Or.inl h), fun h => h' (Or.inr h)⟩
  have hb := Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hi
  refine hb ?_
  rw [M.toExtendedBordismB.toBordismB.boundary_eq]
  rcases mem_ends_collaredBordism M.shape p.2.2.2.1 hall with ⟨t, ht, e⟩ | ⟨t, ht, e⟩
  · obtain ⟨z, hz⟩ := exists_collaredSpace_eq_inEnd M _ ht e
    exact Or.inl ⟨(Manifold.halfLineMk 0, z), by simp [Manifold.halfLineMk], hz⟩
  · obtain ⟨z, hz⟩ := exists_collaredSpace_eq_outEnd M _ ht e
    exact Or.inr ⟨(Manifold.halfLineMk 0, z), by simp [Manifold.halfLineMk], hz⟩

/-- **The front side in a half of a composite.**  A map of manifolds read by a marking of collared
decorated bordisms that keeps the stars off the ends, and an isomorphism, keeps the front side
near the interior points of the walls. -/
theorem eventually_mem_front_half (hD : HasTwoSidedWalls D) {M : DefectCobordism S S'}
    {X : DefectCobordism T T'} (hM : HasNoLowerStrata M.shape.complex)
    (hX : HasNoLowerStrata X.shape.complex) {Q : StratifiedComplex D.Label 0} {f : ℕ → ℕ}
    (hf : InjOn f M.shape.collaredBordism.complex.vertices)
    (hfs : ∀ s ∈ M.shape.collaredBordism.complex.faces, s.image f ∈ Q.faces)
    (hstar : ∀ v ∈ M.shape.collaredBordism.complex.vertices,
      v ∉ M.shape.collaredBordism.inMap '' S.shape.complex.vertices →
      v ∉ M.shape.collaredBordism.outMap '' S'.shape.complex.vertices →
      Q.link (f v) = (M.shape.collaredBordism.complex.link v).map f ∧
        Q.label {f v} = M.shape.collaredBordism.complex.label {v})
    (e : Iso Q X.shape.collaredBordism.complex)
    {ψ : M.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier}
    (hψ : Continuous ψ)
    (hψe : ∀ p, ψ (collaredSpace M p) = collaredSpace X (e.toHomeomorph (markedPoint hf hfs p)))
    {x : M.toExtendedBordismB.toBordismB.carrier} (hx : x ∈ (cobordismPattern M col).support)
    (hxi : x ∈ (𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier)
    (hψx : ψ x ∈ (cobordismPattern X col).support)
    (hψi : ψ x ∈ (𝓡∂ (2 + 1)).interior X.toExtendedBordismB.toBordismB.carrier) :
    ∀ᶠ y in 𝓝 x, ψ y ∈ (cobordismPattern X col).front ↔ y ∈ (cobordismPattern M col).front := by
  obtain ⟨p, rfl⟩ := (collaredSpace M).surjective x
  obtain ⟨y, A, hy, -⟩ := id hx
  rw [Homeomorph.symm_apply_apply] at hy
  obtain ⟨v, hv, ⟨y₁, la, lb, ⟨Mv⟩⟩, hvv, hv₁, hv₂⟩ := exists_isWallVertex_offEnds hD hM hy hxi
  obtain rfl : y₁ = y := by
    rcases Mv.labelAt_coord p hv with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;> rw [hy] at h <;> simp at h
    exact h.symm
  obtain ⟨hlink, hlab⟩ := hstar v hvv hv₁ hv₂
  have hlabv : Q.label {f v} = some ⟨2, y₁⟩ := hlab.trans Mv.label
  obtain ⟨Mv', hMv'⟩ := Mv.exists_transfer hf hfs hlabv hlink
  have hpos : 0 < (markedPoint hf hfs p).1 (f v) := by rwa [markedPoint_apply hf hfs p hvv]
  have hy' : Q.labelAt (markedPoint hf hfs p) = some ⟨2, y₁⟩ :=
    (Mv'.height_eq_zero_iff hpos).1 ((hMv' p hv).trans ((Mv.height_eq_zero_iff hv).2 hy))
  have hQX : ∃ u, 0 < (e.toHomeomorph (markedPoint hf hfs p)).1 u ∧
      IsWallVertex X.shape.collaredBordism.complex u := by
    obtain ⟨u, hu, hu'⟩ := exists_isWallVertex_interior hD hX hψx hψi
    rw [hψe, Homeomorph.symm_apply_apply] at hu
    exact ⟨u, hu, hu'⟩
  have hcs : ∀ᶠ q in 𝓝 p, e.toHomeomorph (markedPoint hf hfs q) ∈
      frontSet X.shape.collaredBordism.complex ↔
        q ∈ frontSet M.shape.collaredBordism.complex := by
    filter_upwards [(continuous_markedPoint hf hfs).continuousAt.eventually
      (eventually_mem_frontSet_iso zero_le_one e hy' ⟨f v, hpos, y₁, la, lb, ⟨Mv'⟩⟩ hQX),
      eventually_markedPoint_mem_frontSet zero_le_one hf hfs Mv hlabv hlink hv hy]
      with q h₁ h₂ using h₁.trans h₂
  have hsymm : ContinuousAt (collaredSpace M).symm (collaredSpace M p) :=
    (collaredSpace M).symm.continuous.continuousAt
  filter_upwards [eventually_mem_front_cobordismPattern hD hM hx hxi,
    hψ.continuousAt.eventually (eventually_mem_front_cobordismPattern hD hX hψx hψi),
    hsymm.eventually (show ∀ᶠ q in 𝓝 ((collaredSpace M).symm (collaredSpace M p)),
      e.toHomeomorph (markedPoint hf hfs q) ∈ frontSet X.shape.collaredBordism.complex ↔
        q ∈ frontSet M.shape.collaredBordism.complex by
      rwa [Homeomorph.symm_apply_apply])] with z hz hz' hz''
  rw [hz, hz']
  show (collaredSpace X).symm (ψ z) ∈ frontSet X.shape.collaredBordism.complex ↔
    (collaredSpace M).symm z ∈ frontSet M.shape.collaredBordism.complex
  rwa [← (collaredSpace M).apply_symm_apply z, hψe, Homeomorph.symm_apply_apply,
    Homeomorph.symm_apply_apply]

/-- Where the strata agree, so do the walls with external collars and their colours. -/
theorem roomPattern_of_labelAt_eq {M : DefectCobordism S S'} {X : DefectCobordism T T'}
    {a : M.toExtendedBordismB.toBordismB.carrier} {b : X.toExtendedBordismB.toBordismB.carrier}
    (h : X.shape.collaredBordism.complex.labelAt ((collaredSpace X).symm (endCollapse _ b)) =
      M.shape.collaredBordism.complex.labelAt ((collaredSpace M).symm (endCollapse _ a))) :
    (b ∈ (roomPattern X col).support ↔ a ∈ (roomPattern M col).support) ∧
      ∀ (ha : a ∈ (roomPattern M col).support) (hb : b ∈ (roomPattern X col).support),
        (roomPattern X col).colour ⟨b, hb⟩ = (roomPattern M col).colour ⟨a, ha⟩ := by
  refine ⟨exists_congr fun y => exists_congr fun A => by rw [h], fun ha hb => ?_⟩
  obtain ⟨y, A, hy, -⟩ := id ha
  exact Option.some_inj.1 <| (colour_complexPattern (h := collaredSpace X) ⟨_, hb⟩
    (h.trans hy)).symm.trans (colour_complexPattern (h := collaredSpace M) ⟨_, ha⟩ hy)

variable {M : DefectCobordism S S'} {M' : DefectCobordism S' S''} {X : DefectCobordism S S''}

/-- Away from the rooms a point is the squeeze of its collapse. -/
theorem endSqueeze_endCollapse {y : M.toExtendedBordismB.toBordismB.carrier}
    (hy : endCollapse M.toExtendedBordismB.toBordismB y ∈
      (𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier) :
    endSqueeze M.toExtendedBordismB.toBordismB (endCollapse _ y) = y := by
  have hb := Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hy
  rw [M.toExtendedBordismB.toBordismB.boundary_eq] at hb
  rcases mem_rooms_or_mem_range_endSqueeze M.toExtendedBordismB.toBordismB y with
    ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨x', rfl⟩
  · exact absurd (Or.inl ⟨(Manifold.halfLineMk 0, q.2), by simp [Manifold.halfLineMk],
      (endCollapse_inCollar _ hq).symm⟩) hb
  · exact absurd (Or.inr ⟨(Manifold.halfLineMk 0, q.2), by simp [Manifold.halfLineMk],
      (endCollapse_outCollar _ hq).symm⟩) hb
  · rw [endCollapse_endSqueeze]

/-- The squeeze takes the ends to the inner rims of the rooms. -/
theorem endSqueeze_inEnd (M : DefectCobordism S S') (a : S.toExtendedSurface.surface.carrier) :
    endSqueeze M.toExtendedBordismB.toBordismB (M.toExtendedBordismB.toBordismB.inEnd a) =
        M.toExtendedBordismB.toBordismB.inCollar (Manifold.halfLineMk 1, a) := by
  rw [endSqueeze]
  show Manifold.collarTwist _ _ (Manifold.collarTwist _ _
    (M.toExtendedBordismB.toBordismB.inCollar (Manifold.halfLineMk 0, a))) = _
  rw [Manifold.collarTwist_apply M.toExtendedBordismB.toBordismB.injective_inCollar,
    collarTwist_outCollar_inCollar]
  refine congrArg _ (Prod.ext ?_ rfl)
  show Manifold.halfLineMk _ = _
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, insetProfile_zero zero_le_one]

/-- The squeeze takes the outgoing end to the inner rim of its room. -/
theorem endSqueeze_outEnd (M : DefectCobordism S S') (a : S'.toExtendedSurface.surface.carrier) :
    endSqueeze M.toExtendedBordismB.toBordismB (M.toExtendedBordismB.toBordismB.outEnd a) =
        M.toExtendedBordismB.toBordismB.outCollar (Manifold.halfLineMk 1, a) := by
  rw [endSqueeze]
  show Manifold.collarTwist _ _ (Manifold.collarTwist _ _
    (M.toExtendedBordismB.toBordismB.outCollar (Manifold.halfLineMk 0, a))) = _
  rw [collarTwist_inCollar_outCollar,
    Manifold.collarTwist_apply M.toExtendedBordismB.toBordismB.injective_outCollar]
  refine congrArg _ (Prod.ext ?_ rfl)
  show Manifold.halfLineMk _ = _
  rw [Manifold.halfLineCoord_mk_of_nonneg le_rfl, insetProfile_zero zero_le_one]

/-- Every point lies in a room or is the squeeze of an interior point. -/
theorem mem_rooms_or_mem_middle (M : DefectCobordism S S')
    (x : M.toExtendedBordismB.toBordismB.carrier) :
    (∃ q, q.1.1 0 ≤ 1 ∧ M.toExtendedBordismB.toBordismB.inCollar q = x) ∨
      (∃ q, q.1.1 0 ≤ 1 ∧ M.toExtendedBordismB.toBordismB.outCollar q = x) ∨
        x ∈ endSqueeze M.toExtendedBordismB.toBordismB ''
          (𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier := by
  rcases mem_rooms_or_mem_range_endSqueeze M.toExtendedBordismB.toBordismB x with
    h | h | ⟨x', rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  have h1 : ∀ t : EuclideanHalfSpace 1, t.1 0 = 0 → t = Manifold.halfLineMk 0 := fun t ht =>
    Manifold.halfLine_ext ((show Manifold.halfLineCoord t = 0 from ht).trans
      (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
  have hle : (Manifold.halfLineMk (1 : ℝ) : EuclideanHalfSpace 1).1 0 ≤ 1 :=
    (Manifold.halfLineCoord_mk_of_nonneg zero_le_one).le
  by_cases hb : x' ∈ (𝓡∂ (2 + 1)).boundary M.toExtendedBordismB.toBordismB.carrier
  · rw [M.toExtendedBordismB.toBordismB.boundary_eq] at hb
    rcases hb with ⟨⟨t, p⟩, ht, rfl⟩ | ⟨⟨t, p⟩, ht, rfl⟩
    · exact Or.inl ⟨(Manifold.halfLineMk 1, p), hle, by
        rw [h1 t ht]; exact (endSqueeze_inEnd M p).symm⟩
    · exact Or.inr (Or.inl ⟨(Manifold.halfLineMk 1, p), hle, by
        rw [h1 t ht]; exact (endSqueeze_outEnd M p).symm⟩)
  · exact Or.inr (Or.inr ⟨x', by rwa [← ModelWithCorners.compl_boundary], rfl⟩)

/-- Squeezed interior wall points come up to the inner rim of the outgoing room. -/
theorem frequently_middle_outRim (M : DefectCobordism S S')
    {a : S'.toExtendedSurface.surface.carrier} (ha : a ∈ (surfacePattern S' col).support) :
    ∃ᶠ x in 𝓝 (M.toExtendedBordismB.toBordismB.outCollar (Manifold.halfLineMk 1, a)),
      x ∈ (roomPattern M col).support ∧ x ∈ endSqueeze M.toExtendedBordismB.toBordismB ''
        (𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier := by
  set z := (surfaceSpace S').symm a with hz
  let G : ℝ → M.toExtendedBordismB.toBordismB.carrier := fun s =>
    collaredSpace M (outPrism M.shape (z, projIcc 0 2 zero_le_two (2 - s)))
  have hGc : Continuous G :=
    (collaredSpace M).continuous.comp ((isClosedEmbedding_prismMap _ _).continuous.comp
      (continuous_const.prodMk (continuous_projIcc.comp (continuous_const.sub continuous_id))))
  have hlim : Tendsto (fun s => endSqueeze M.toExtendedBordismB.toBordismB (G s)) (𝓝[>] 0)
      (𝓝 (M.toExtendedBordismB.toBordismB.outCollar (Manifold.halfLineMk 1, a))) := by
    have h := (((continuous_endSqueeze _).comp hGc).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h0 : G 0 = M.toExtendedBordismB.toBordismB.outEnd a := by
      simp only [G, sub_zero, projIcc_right]
      exact (collaredSpace_outPrism_two M _).trans
        (congrArg _ ((surfaceSpace S').apply_symm_apply a))
    simp only [comp_apply, h0, endSqueeze_outEnd] at h
    exact h
  refine hlim.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 from two_pos)] with s hs
  refine ⟨?_, G s, ?_, rfl⟩
  · obtain ⟨y, A, hy, hA⟩ := ha
    refine ⟨y, A, ?_, hA⟩
    rw [endCollapse_endSqueeze, Homeomorph.symm_apply_apply, outPrism, labelAt_prismMap]
    exact hy
  · rw [← ModelWithCorners.compl_boundary]
    intro hb
    rw [M.toExtendedBordismB.toBordismB.boundary_eq] at hb
    have hproj : ((projIcc (0 : ℝ) 2 zero_le_two (2 - s) : Icc (0 : ℝ) 2) : ℝ) = 2 - s := by
      rw [projIcc_of_mem _ ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    rcases hb with ⟨⟨t, p⟩, ht, hp⟩ | ⟨⟨t, p⟩, ht, hp⟩
    all_goals
      obtain rfl : t = Manifold.halfLineMk 0 := Manifold.halfLine_ext
        ((show Manifold.halfLineCoord t = 0 from ht).trans
          (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
    · have h := collaredSpace_inPrism_zero M ((surfaceSpace S).symm p)
      rw [(surfaceSpace S).apply_symm_apply] at h
      exact inPrism_ne_outPrism M.shape _ _ ((collaredSpace M).injective (h.trans hp))
    · have h := collaredSpace_outPrism_two M ((surfaceSpace S').symm p)
      rw [(surfaceSpace S').apply_symm_apply] at h
      have h2 := congrArg (fun q : S'.shape.complex.Space × Icc (0 : ℝ) 2 => (q.2 : ℝ))
        ((isClosedEmbedding_prismMap _ _).injective ((collaredSpace M).injective (h.trans hp)))
      simp only [hproj] at h2
      linarith [hs.1]

/-- Squeezed interior wall points come up to the inner rim of the incoming room. -/
theorem frequently_middle_inRim (M : DefectCobordism S S')
    {a : S.toExtendedSurface.surface.carrier} (ha : a ∈ (surfacePattern S col).support) :
    ∃ᶠ x in 𝓝 (M.toExtendedBordismB.toBordismB.inCollar (Manifold.halfLineMk 1, a)),
      x ∈ (roomPattern M col).support ∧ x ∈ endSqueeze M.toExtendedBordismB.toBordismB ''
        (𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier := by
  set z := (surfaceSpace S).symm a with hz
  let G : ℝ → M.toExtendedBordismB.toBordismB.carrier := fun s =>
    collaredSpace M (inPrism M.shape (z, projIcc 0 2 zero_le_two s))
  have hGc : Continuous G :=
    (collaredSpace M).continuous.comp ((isClosedEmbedding_prismMap _ _).continuous.comp
      (continuous_const.prodMk continuous_projIcc))
  have hlim : Tendsto (fun s => endSqueeze M.toExtendedBordismB.toBordismB (G s)) (𝓝[>] 0)
      (𝓝 (M.toExtendedBordismB.toBordismB.inCollar (Manifold.halfLineMk 1, a))) := by
    have h := (((continuous_endSqueeze _).comp hGc).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    have h0 : G 0 = M.toExtendedBordismB.toBordismB.inEnd a := by
      simp only [G, projIcc_left]
      exact (collaredSpace_inPrism_zero M _).trans
        (congrArg _ ((surfaceSpace S).apply_symm_apply a))
    simp only [comp_apply, h0, endSqueeze_inEnd] at h
    exact h
  refine hlim.frequently (Eventually.frequently ?_)
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 2 from two_pos)] with s hs
  refine ⟨?_, G s, ?_, rfl⟩
  · obtain ⟨y, A, hy, hA⟩ := ha
    refine ⟨y, A, ?_, hA⟩
    rw [endCollapse_endSqueeze, Homeomorph.symm_apply_apply, inPrism, labelAt_prismMap]
    exact hy
  · rw [← ModelWithCorners.compl_boundary]
    intro hb
    rw [M.toExtendedBordismB.toBordismB.boundary_eq] at hb
    have hproj : ((projIcc (0 : ℝ) 2 zero_le_two s : Icc (0 : ℝ) 2) : ℝ) = s := by
      rw [projIcc_of_mem _ ⟨hs.1.le, hs.2.le⟩]
    rcases hb with ⟨⟨t, p⟩, ht, hp⟩ | ⟨⟨t, p⟩, ht, hp⟩
    all_goals
      obtain rfl : t = Manifold.halfLineMk 0 := Manifold.halfLine_ext
        ((show Manifold.halfLineCoord t = 0 from ht).trans
          (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
    · have h := collaredSpace_inPrism_zero M ((surfaceSpace S).symm p)
      rw [(surfaceSpace S).apply_symm_apply] at h
      have h2 := congrArg (fun q : S.shape.complex.Space × Icc (0 : ℝ) 2 => (q.2 : ℝ))
        ((isClosedEmbedding_prismMap _ _).injective ((collaredSpace M).injective (h.trans hp)))
      simp only [hproj] at h2
      linarith [hs.1]
    · have h := collaredSpace_outPrism_two M ((surfaceSpace S').symm p)
      rw [(surfaceSpace S').apply_symm_apply] at h
      exact inPrism_ne_outPrism M.shape _ _ ((collaredSpace M).injective (h.trans hp)).symm

variable
  {j₁ : M.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier}
  {j₂ : M'.toExtendedBordismB.toBordismB.carrier → X.toExtendedBordismB.toBordismB.carrier}
  {hj : BordismB.IsGluing M.toExtendedBordismB.toBordismB M'.toExtendedBordismB.toBordismB
    X.toExtendedBordismB.toBordismB j₁ j₂}
  {e : Iso (M.shape.collaredBordism.comp M'.shape.collaredBordism).complex
    X.shape.collaredBordism.complex}
  {h k : X.toExtendedBordismB.toBordismB.carrier ≃ₜ X.toExtendedBordismB.toBordismB.carrier}

/-- The first piece meets the boundary of the gluing in its incoming end only. -/
theorem mem_interior_left (hj : BordismB.IsGluing M.toExtendedBordismB.toBordismB
      M'.toExtendedBordismB.toBordismB X.toExtendedBordismB.toBordismB j₁ j₂)
    {z : M.toExtendedBordismB.toBordismB.carrier}
    (hz : ∀ a, M.toExtendedBordismB.toBordismB.inEnd a ≠ z) :
    j₁ z ∈ (𝓡∂ (2 + 1)).interior X.toExtendedBordismB.toBordismB.carrier := by
  rw [← ModelWithCorners.compl_boundary]
  intro hb
  rw [(gluedRecollar hj).boundary_eq] at hb
  rcases hb with ⟨⟨t, p⟩, ht, hp⟩ | ⟨⟨t, p⟩, -, hp⟩
  · obtain rfl : t = Manifold.halfLineMk 0 := Manifold.halfLine_ext
      ((show Manifold.halfLineCoord t = 0 from ht).trans
        (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
    exact hz p (hj.injective_left hp)
  · obtain ⟨y, -, h₂⟩ := (hj.eq_iff _ _).1 hp.symm
    exact Set.disjoint_left.1 M'.toExtendedBordismB.toBordismB.disjoint_range ⟨_, h₂.symm⟩
      ⟨_, rfl⟩

/-- The second piece meets the boundary of the gluing in its outgoing end only. -/
theorem mem_interior_right (hj : BordismB.IsGluing M.toExtendedBordismB.toBordismB
      M'.toExtendedBordismB.toBordismB X.toExtendedBordismB.toBordismB j₁ j₂)
    {z : M'.toExtendedBordismB.toBordismB.carrier}
    (hz : ∀ a, M'.toExtendedBordismB.toBordismB.outEnd a ≠ z) :
    j₂ z ∈ (𝓡∂ (2 + 1)).interior X.toExtendedBordismB.toBordismB.carrier := by
  rw [← ModelWithCorners.compl_boundary]
  intro hb
  rw [(gluedRecollar hj).boundary_eq] at hb
  rcases hb with ⟨⟨t, p⟩, -, hp⟩ | ⟨⟨t, p⟩, ht, hp⟩
  · obtain ⟨y, h₁, -⟩ := (hj.eq_iff _ _).1 hp
    exact Set.disjoint_left.1 M.toExtendedBordismB.toBordismB.disjoint_range ⟨_, rfl⟩
      ⟨_, h₁.symm⟩
  · obtain rfl : t = Manifold.halfLineMk 0 := Manifold.halfLine_ext
      ((show Manifold.halfLineCoord t = 0 from ht).trans
        (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
    exact hz p (hj.injective_right hp)

/-- The squeeze at the outgoing end keeps interior points interior. -/
theorem collarTwist_outCollar_mem_interior {u : M.toExtendedBordismB.toBordismB.carrier}
    (hu : u ∈ (𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier) (a) :
    M.toExtendedBordismB.toBordismB.inEnd a ≠
      Manifold.collarTwist M.toExtendedBordismB.toBordismB.outCollar (insetProfile 1) u := fun h => by
  refine Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hu ?_
  rw [M.toExtendedBordismB.toBordismB.boundary_eq]
  refine Or.inl ⟨(Manifold.halfLineMk 0, a), by simp [Manifold.halfLineMk], ?_⟩
  have h' := congrArg (Manifold.collarTwist M.toExtendedBordismB.toBordismB.outCollar
    collapseProfile) h
  rwa [collarTwist_collapseProfile_inset M.toExtendedBordismB.toBordismB.isOpenEmbedding_outCollar,
    show M.toExtendedBordismB.toBordismB.inEnd a = M.toExtendedBordismB.toBordismB.inCollar
      (Manifold.halfLineMk 0, a) from rfl, collarTwist_outCollar_inCollar] at h'

/-- The squeeze at the incoming end keeps interior points interior. -/
theorem collarTwist_inCollar_mem_interior {u : M.toExtendedBordismB.toBordismB.carrier}
    (hu : u ∈ (𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier) (a) :
    M.toExtendedBordismB.toBordismB.outEnd a ≠
      Manifold.collarTwist M.toExtendedBordismB.toBordismB.inCollar (insetProfile 1) u := fun h => by
  refine Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary hu ?_
  rw [M.toExtendedBordismB.toBordismB.boundary_eq]
  refine Or.inr ⟨(Manifold.halfLineMk 0, a), by simp [Manifold.halfLineMk], ?_⟩
  have h' := congrArg (Manifold.collarTwist M.toExtendedBordismB.toBordismB.inCollar
    collapseProfile) h
  rwa [collarTwist_collapseProfile_inset M.toExtendedBordismB.toBordismB.isOpenEmbedding_inCollar,
    show M.toExtendedBordismB.toBordismB.outEnd a = M.toExtendedBordismB.toBordismB.outCollar
      (Manifold.halfLineMk 0, a) from rfl, collarTwist_inCollar_outCollar] at h'

/-- A point of positive depth in a collar is interior. -/
theorem collar_mem_interior (M : DefectCobordism S S') :
    (∀ q, 0 < Manifold.halfLineCoord q.1 → M.toExtendedBordismB.toBordismB.inCollar q ∈
      (𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier) ∧
    ∀ q, 0 < Manifold.halfLineCoord q.1 → M.toExtendedBordismB.toBordismB.outCollar q ∈
      (𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier := by
  constructor <;> intro q hq <;> rw [← ModelWithCorners.compl_boundary] <;> intro hb <;>
    rw [M.toExtendedBordismB.toBordismB.boundary_eq] at hb <;>
    rcases hb with ⟨p, hp, hpq⟩ | ⟨p, hp, hpq⟩
  · rw [M.toExtendedBordismB.toBordismB.injective_inCollar hpq] at hp
    exact hq.ne' hp
  · exact Set.disjoint_left.1 M.toExtendedBordismB.toBordismB.disjoint_range ⟨q, rfl⟩ ⟨p, hpq⟩
  · exact Set.disjoint_left.1 M.toExtendedBordismB.toBordismB.disjoint_range ⟨p, hpq⟩ ⟨q, rfl⟩
  · rw [M.toExtendedBordismB.toBordismB.injective_outCollar hpq] at hp
    exact hq.ne' hp

namespace IsCompositeModel

variable (hm : IsCompositeModel hj e h k)
include hm

/-- The first piece, collapsed in the composite. -/
theorem endCollapse_left :
    (∀ q, q.1.1 0 ≤ 1 → endCollapse _ (k (j₁ (M.toExtendedBordismB.toBordismB.inCollar q))) =
      X.toExtendedBordismB.toBordismB.inEnd q.2) ∧
    (∀ q, q.1.1 0 ≤ 1 → endCollapse _ (k (j₁ (M.toExtendedBordismB.toBordismB.outCollar q))) =
      h (j₁ (M.toExtendedBordismB.toBordismB.outCollar q))) ∧
    ∀ u, endCollapse _ (k (j₁ (endSqueeze M.toExtendedBordismB.toBordismB u))) =
      h (j₁ (Manifold.collarTwist M.toExtendedBordismB.toBordismB.outCollar (insetProfile 1) u)) := by
  refine ⟨fun q hq => ?_, fun q _ => ?_, fun u => ?_⟩
  · rw [hm.apply_inRoom q hq, endCollapse_inCollar _ hq]
  · rw [hm.endCollapse_apply, endCollapse, collarTwist_outCollar_left hj,
      collarTwist_inCollar_left hj, collarTwist_inCollar_outCollar]
  · rw [hm.endCollapse_apply, endCollapse, collarTwist_outCollar_left hj,
      collarTwist_inCollar_left hj, endSqueeze,
      collarTwist_comm M.toExtendedBordismB.toBordismB,
      collarTwist_collapseProfile_inset M.toExtendedBordismB.toBordismB.isOpenEmbedding_inCollar]

/-- The second piece, collapsed in the composite. -/
theorem endCollapse_right :
    (∀ q, q.1.1 0 ≤ 1 → endCollapse _ (k (j₂ (M'.toExtendedBordismB.toBordismB.outCollar q))) =
      X.toExtendedBordismB.toBordismB.outEnd q.2) ∧
    (∀ q, q.1.1 0 ≤ 1 → endCollapse _ (k (j₂ (M'.toExtendedBordismB.toBordismB.inCollar q))) =
      h (j₂ (M'.toExtendedBordismB.toBordismB.inCollar q))) ∧
    ∀ u, endCollapse _ (k (j₂ (endSqueeze M'.toExtendedBordismB.toBordismB u))) =
      h (j₂ (Manifold.collarTwist M'.toExtendedBordismB.toBordismB.inCollar (insetProfile 1) u)) := by
  refine ⟨fun q hq => ?_, fun q _ => ?_, fun u => ?_⟩
  · rw [hm.apply_outRoom q hq, endCollapse_outCollar _ hq]
  · rw [hm.endCollapse_apply, endCollapse, collarTwist_outCollar_right hj,
      collarTwist_outCollar_inCollar, collarTwist_inCollar_right hj]
  · rw [hm.endCollapse_apply, endCollapse, collarTwist_outCollar_right hj, endSqueeze,
      collarTwist_collapseProfile_inset M'.toExtendedBordismB.toBordismB.isOpenEmbedding_outCollar,
      collarTwist_inCollar_right hj]

/-- The strata of the first piece are those of the composite. -/
theorem labelAt_left (w : M.toExtendedBordismB.toBordismB.carrier) :
    X.shape.complex.labelAt ((bordismSpace X).symm (endCollapse _ (k (j₁ w)))) =
      M.shape.complex.labelAt ((bordismSpace M).symm (endCollapse _ w)) := by
  rw [← labelAt_collaredSpace, ← labelAt_collaredSpace]
  obtain ⟨hEi, hEs, hEm⟩ := hm.endCollapse_left
  rcases mem_rooms_or_mem_range_endSqueeze M.toExtendedBordismB.toBordismB w with
    ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨u, rfl⟩
  · rw [hEi q hq, endCollapse_inCollar _ hq, labelAt_collaredSpace_inEnd,
      labelAt_collaredSpace_inEnd]
  · rw [hEs q hq, endCollapse_outCollar _ hq, labelAt_collaredSpace_outEnd]
    exact hm.labelAt_seam_left q hq
  · obtain ⟨p, rfl⟩ := (collaredSpace M).surjective u
    rw [hEm, hm.apply_left, Homeomorph.symm_apply_apply, e.labelAt_eq, labelAt_leftPoint,
      endCollapse_endSqueeze, Homeomorph.symm_apply_apply]

/-- The strata of the second piece are those of the composite. -/
theorem labelAt_right (w : M'.toExtendedBordismB.toBordismB.carrier) :
    X.shape.complex.labelAt ((bordismSpace X).symm (endCollapse _ (k (j₂ w)))) =
      M'.shape.complex.labelAt ((bordismSpace M').symm (endCollapse _ w)) := by
  rw [← labelAt_collaredSpace, ← labelAt_collaredSpace]
  obtain ⟨hEo, hEs, hEm⟩ := hm.endCollapse_right
  rcases mem_rooms_or_mem_range_endSqueeze M'.toExtendedBordismB.toBordismB w with
    ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ | ⟨u, rfl⟩
  · rw [hEs q hq, endCollapse_inCollar _ hq, labelAt_collaredSpace_inEnd]
    exact hm.labelAt_seam_right q hq
  · rw [hEo q hq, endCollapse_outCollar _ hq, labelAt_collaredSpace_outEnd,
      labelAt_collaredSpace_outEnd]
  · obtain ⟨p, rfl⟩ := (collaredSpace M').surjective u
    rw [hEm, hm.apply_right, Homeomorph.symm_apply_apply, e.labelAt_eq, labelAt_rightPoint,
      endCollapse_endSqueeze, Homeomorph.symm_apply_apply]

/-- **The walls of the first piece go to those of the composite.** -/
theorem isCarried_left (hD : HasTwoSidedWalls D) (hM : HasNoLowerStrata M.shape.complex)
    (hX : HasNoLowerStrata X.shape.complex) :
    (roomPattern M col).IsCarried j₁ (pullPattern k (roomPattern X col)) := by
  suffices h' : (roomPattern M col).IsCarried (k ∘ j₁) (roomPattern X col) from
    ⟨h'.mem_support_iff, h'.mem_front_iff, h'.colour_eq⟩
  obtain ⟨hEi, hEs, hEm⟩ := hm.endCollapse_left
  have hin := hm.apply_inEnd
  have hout := hm.apply_outEnd
  have hlab : ∀ w, X.shape.collaredBordism.complex.labelAt
      ((collaredSpace X).symm (endCollapse _ (k (j₁ w)))) =
      M.shape.collaredBordism.complex.labelAt ((collaredSpace M).symm (endCollapse _ w)) :=
    fun w => by rw [labelAt_collaredSpace, labelAt_collaredSpace, hm.labelAt_left w]
  have hK : Continuous (k ∘ j₁) := k.continuous.comp hj.continuous_left
  have hint : ∀ z, (∀ a, M.toExtendedBordismB.toBordismB.inEnd a ≠ z) →
      k (j₁ z) ∈ (𝓡∂ (2 + 1)).interior X.toExtendedBordismB.toBordismB.carrier := fun z hz =>
    apply_mem_interior k hm.isOrientedRelEnds.apply_inEnd hm.isOrientedRelEnds.apply_outEnd
      (mem_interior_left hj hz)
  refine isCarried_of_rooms (isTameOn_roomPattern hD hM) (isTameOn_roomPattern hD hX) hK
    (fun w => (roomPattern_of_labelAt_eq (hlab w)).1)
    (fun w => (roomPattern_of_labelAt_eq (hlab w.1)).2 w.2 _)
    (fun _ hy => notMem_front_roomPattern hy) (fun _ hy => notMem_front_roomPattern hy)
    (fun z hz => hint z fun a ha => Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary
      hz (M.toExtendedBordismB.toBordismB.boundary_eq ▸
        Or.inl ⟨(Manifold.halfLineMk 0, a), by simp [Manifold.halfLineMk], ha⟩))
    M.toExtendedBordismB.toBordismB.isOpenEmbedding_inCollar (Sa := (surfacePattern S col).support)
    (fun q hq => ?_) (fun q hq => ?_) (collar_mem_interior M).1
    M.toExtendedBordismB.toBordismB.isOpenEmbedding_outCollar
    (Sb := (surfacePattern S' col).support) (Fb := (surfacePattern S' col).front)
    (fun q hq => ?_) (fun q hq => ?_) (collar_mem_interior M).2
    (fun b => hint _ fun a ha => Set.disjoint_left.1
      M.toExtendedBordismB.toBordismB.disjoint_range ⟨_, ha⟩ ⟨_, rfl⟩)
    (Mid := endSqueeze M.toExtendedBordismB.toBordismB ''
      (𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier)
    ?_ (fun b hb => frequently_middle_outRim M hb) fun x _ => mem_rooms_or_mem_middle M x
  · show endCollapse _ _ ∈ (cobordismPattern M col).support ↔ _
    rw [endCollapse_inCollar _ hq]
    exact exists_congr fun y => exists_congr fun A => by rw [labelAt_collaredSpace_inEnd]
  · show endCollapse _ _ ∈ (cobordismPattern X col).front ↔
      endCollapse _ _ ∈ (cobordismPattern M col).front
    rw [comp_apply, hEi q hq, endCollapse_inCollar _ hq, mem_front_inEnd, mem_front_inEnd]
  · show endCollapse _ _ ∈ (cobordismPattern M col).support ↔ _
    rw [endCollapse_outCollar _ hq]
    exact exists_congr fun y => exists_congr fun A => by rw [labelAt_collaredSpace_outEnd]
  · show endCollapse _ _ ∈ (cobordismPattern M col).front ↔ _
    rw [endCollapse_outCollar _ hq, mem_front_outEnd]
  rintro _ hx ⟨u, hu, rfl⟩
  set ψ := fun u => h (j₁ (Manifold.collarTwist M.toExtendedBordismB.toBordismB.outCollar
    (insetProfile 1) u)) with hψ
  have hψc : Continuous ψ := h.continuous.comp (hj.continuous_left.comp
    (continuous_collarTwist_insetProfile M.toExtendedBordismB.toBordismB.isOpenEmbedding_outCollar 1))
  have hxu : u ∈ (cobordismPattern M col).support := by
    have h' : endCollapse _ (endSqueeze M.toExtendedBordismB.toBordismB u) ∈
      (cobordismPattern M col).support := hx
    rwa [endCollapse_endSqueeze] at h'
  have hψu : ψ u ∈ (cobordismPattern X col).support := by
    obtain ⟨p, rfl⟩ := (collaredSpace M).surjective u
    obtain ⟨y, A, hy, hA⟩ := hxu
    refine ⟨y, A, ?_, hA⟩
    rw [Homeomorph.symm_apply_apply] at hy
    simp only [hψ]
    rw [hm.apply_left, Homeomorph.symm_apply_apply, e.labelAt_eq, labelAt_leftPoint, hy]
  have hev := eventually_mem_front_half hD hM hX (Prebordism.injOn_three _)
    (image_left_mem_comp M.shape.collaredBordism M'.shape.collaredBordism)
    (fun v hv _ hv₂ => link_left_comp M.shape.collaredBordism M'.shape.collaredBordism hv hv₂) e
    hψc hm.apply_left hxu hu hψu
    (apply_mem_interior h hin hout (mem_interior_left hj (collarTwist_outCollar_mem_interior hu)))
  have hev' := ((continuous_endCollapse M.toExtendedBordismB.toBordismB).tendsto
    (endSqueeze M.toExtendedBordismB.toBordismB u))
  rw [endCollapse_endSqueeze] at hev'
  have hopen : (𝓡∂ (2 + 1)).interior M.toExtendedBordismB.toBordismB.carrier ∈ 𝓝 u := by
    refine IsOpen.mem_nhds ?_ hu
    rw [← ModelWithCorners.compl_boundary, ← Canon.manifoldBoundary_eq_boundary]
    have := isTopologicalManifoldWithBoundary_carrier M.toExtendedBordismB.toBordismB
    exact Canon.isClosed_manifoldBoundary.isOpen_compl
  filter_upwards [hev'.eventually hev, hev'.eventually hopen] with y hy hyi
  show endCollapse _ (k (j₁ y)) ∈ (cobordismPattern X col).front ↔
    endCollapse _ y ∈ (cobordismPattern M col).front
  conv_lhs => rw [← endSqueeze_endCollapse hyi, hEm]
  exact hy

/-- **The walls of the second piece go to those of the composite.** -/
theorem isCarried_right (hD : HasTwoSidedWalls D) (hM' : HasNoLowerStrata M'.shape.complex)
    (hX : HasNoLowerStrata X.shape.complex) :
    (roomPattern M' col).IsCarried j₂ (pullPattern k (roomPattern X col)) := by
  suffices h' : (roomPattern M' col).IsCarried (k ∘ j₂) (roomPattern X col) from
    ⟨h'.mem_support_iff, h'.mem_front_iff, h'.colour_eq⟩
  obtain ⟨hEo, hEs, hEm⟩ := hm.endCollapse_right
  have hlab : ∀ w, X.shape.collaredBordism.complex.labelAt
      ((collaredSpace X).symm (endCollapse _ (k (j₂ w)))) =
      M'.shape.collaredBordism.complex.labelAt ((collaredSpace M').symm (endCollapse _ w)) :=
    fun w => by rw [labelAt_collaredSpace, labelAt_collaredSpace, hm.labelAt_right w]
  have hK : Continuous (k ∘ j₂) := k.continuous.comp hj.continuous_right
  have hint : ∀ z, (∀ a, M'.toExtendedBordismB.toBordismB.outEnd a ≠ z) →
      k (j₂ z) ∈ (𝓡∂ (2 + 1)).interior X.toExtendedBordismB.toBordismB.carrier := fun z hz =>
    apply_mem_interior k hm.isOrientedRelEnds.apply_inEnd hm.isOrientedRelEnds.apply_outEnd
      (mem_interior_right hj hz)
  refine isCarried_of_rooms (isTameOn_roomPattern hD hM') (isTameOn_roomPattern hD hX) hK
    (fun w => (roomPattern_of_labelAt_eq (hlab w)).1)
    (fun w => (roomPattern_of_labelAt_eq (hlab w.1)).2 w.2 _)
    (fun _ hy => notMem_front_roomPattern hy) (fun _ hy => notMem_front_roomPattern hy)
    (fun z hz => hint z fun a ha => Set.disjoint_left.1 ModelWithCorners.disjoint_interior_boundary
      hz (M'.toExtendedBordismB.toBordismB.boundary_eq ▸
        Or.inr ⟨(Manifold.halfLineMk 0, a), by simp [Manifold.halfLineMk], ha⟩))
    M'.toExtendedBordismB.toBordismB.isOpenEmbedding_outCollar
    (Sa := (surfacePattern S'' col).support)
    (fun q hq => ?_) (fun q hq => ?_) (collar_mem_interior M').2
    M'.toExtendedBordismB.toBordismB.isOpenEmbedding_inCollar
    (Sb := (surfacePattern S' col).support) (Fb := (surfacePattern S' col).front)
    (fun q hq => ?_) (fun q hq => ?_) (collar_mem_interior M').1
    (fun b => hint _ fun a ha => Set.disjoint_right.1
      M'.toExtendedBordismB.toBordismB.disjoint_range ⟨_, ha⟩ ⟨_, rfl⟩)
    (Mid := endSqueeze M'.toExtendedBordismB.toBordismB ''
      (𝓡∂ (2 + 1)).interior M'.toExtendedBordismB.toBordismB.carrier)
    ?_ (fun b hb => frequently_middle_inRim M' hb) fun x _ => or_left_comm.1
      (mem_rooms_or_mem_middle M' x)
  · show endCollapse _ _ ∈ (cobordismPattern M' col).support ↔ _
    rw [endCollapse_outCollar _ hq]
    exact exists_congr fun y => exists_congr fun A => by rw [labelAt_collaredSpace_outEnd]
  · show endCollapse _ _ ∈ (cobordismPattern X col).front ↔
      endCollapse _ _ ∈ (cobordismPattern M' col).front
    rw [comp_apply, hEo q hq, endCollapse_outCollar _ hq, mem_front_outEnd, mem_front_outEnd]
  · show endCollapse _ _ ∈ (cobordismPattern M' col).support ↔ _
    rw [endCollapse_inCollar _ hq]
    exact exists_congr fun y => exists_congr fun A => by rw [labelAt_collaredSpace_inEnd]
  · show endCollapse _ _ ∈ (cobordismPattern M' col).front ↔ _
    rw [endCollapse_inCollar _ hq, mem_front_inEnd]
  rintro _ hx ⟨u, hu, rfl⟩
  set ψ := fun u => h (j₂ (Manifold.collarTwist M'.toExtendedBordismB.toBordismB.inCollar
    (insetProfile 1) u)) with hψ
  have hψc : Continuous ψ := h.continuous.comp (hj.continuous_right.comp
    (continuous_collarTwist_insetProfile M'.toExtendedBordismB.toBordismB.isOpenEmbedding_inCollar 1))
  have hxu : u ∈ (cobordismPattern M' col).support := by
    have h' : endCollapse _ (endSqueeze M'.toExtendedBordismB.toBordismB u) ∈
      (cobordismPattern M' col).support := hx
    rwa [endCollapse_endSqueeze] at h'
  have hψu : ψ u ∈ (cobordismPattern X col).support := by
    obtain ⟨p, rfl⟩ := (collaredSpace M').surjective u
    obtain ⟨y, A, hy, hA⟩ := hxu
    refine ⟨y, A, ?_, hA⟩
    rw [Homeomorph.symm_apply_apply] at hy
    simp only [hψ]
    rw [hm.apply_right, Homeomorph.symm_apply_apply, e.labelAt_eq, labelAt_rightPoint, hy]
  have hev := eventually_mem_front_half hD hM' hX (Prebordism.injOn_three_add_two _)
    (image_right_mem_comp M.shape.collaredBordism M'.shape.collaredBordism)
    (fun v hv hv₁ _ => link_right_comp M.shape.collaredBordism M'.shape.collaredBordism hv hv₁) e
    hψc hm.apply_right hxu hu hψu
    (apply_mem_interior h hm.apply_inEnd hm.apply_outEnd
      (mem_interior_right hj (collarTwist_inCollar_mem_interior hu)))
  have hev' := ((continuous_endCollapse M'.toExtendedBordismB.toBordismB).tendsto
    (endSqueeze M'.toExtendedBordismB.toBordismB u))
  rw [endCollapse_endSqueeze] at hev'
  have hopen : (𝓡∂ (2 + 1)).interior M'.toExtendedBordismB.toBordismB.carrier ∈ 𝓝 u := by
    refine IsOpen.mem_nhds ?_ hu
    rw [← ModelWithCorners.compl_boundary, ← Canon.manifoldBoundary_eq_boundary]
    have := isTopologicalManifoldWithBoundary_carrier M'.toExtendedBordismB.toBordismB
    exact Canon.isClosed_manifoldBoundary.isOpen_compl
  filter_upwards [hev'.eventually hev, hev'.eventually hopen] with y hy hyi
  show endCollapse _ (k (j₂ y)) ∈ (cobordismPattern X col).front ↔
    endCollapse _ y ∈ (cobordismPattern M' col).front
  conv_lhs => rw [← endSqueeze_endCollapse hyi, hEm]
  exact hy


/-- **The walls of the composite, seen on the gluing, are a wall bordism.** -/
theorem isWallBordism_pullPattern (hD : HasTwoSidedWalls D)
    (hXl : HasNoLowerStrata X.shape.complex) :
    IsWallBordism X.toExtendedBordismB.toBordismB (pullPattern k (roomPattern X col))
      (surfacePattern S col) (surfacePattern S'' col) := by
  refine ⟨?_, ?_, ?_⟩
  · exact isTameOn_pullPattern k (isTameOn_roomPattern hD hXl) fun x hx =>
      apply_mem_interior k hm.isOrientedRelEnds.apply_inEnd hm.isOrientedRelEnds.apply_outEnd hx
  · obtain ⟨ε, hε, hεj⟩ := hj.exists_inCollar
    obtain ⟨δ, hδ, hprod⟩ := (isProductNearEnd_roomPattern_in (M := X) (col := col)).exists_depth
    refine ⟨min (min ε δ) 1, lt_min (lt_min hε hδ) one_pos, fun t ht p => ?_⟩
    simp only [lt_min_iff] at ht
    obtain ⟨⟨htε, htδ⟩, ht1⟩ := ht
    have hk : k (X.toExtendedBordismB.toBordismB.inCollar (t, p)) =
        X.toExtendedBordismB.toBordismB.inCollar (t, p) := by
      conv_lhs => rw [← hεj (t, p) htε, hm.apply_inRoom (t, p) ht1.le]
    obtain ⟨hs, hf, hc⟩ := hprod t htδ p
    refine ⟨?_, ?_, fun h' h'' => ?_⟩
    · show k _ ∈ (roomPattern X col).support ↔ _
      rw [hk, hs]
    · show k _ ∈ (roomPattern X col).front ↔ _
      rw [hk, hf]
    · refine Eq.trans (congrArg (roomPattern X col).colour (Subtype.ext hk)) (hc (hs.2 h'') h'')
  · obtain ⟨ε, hε, hεj⟩ := hj.exists_outCollar
    obtain ⟨δ, hδ, hprod⟩ := (isProductNearEnd_roomPattern_out (M := X) (col := col)).exists_depth
    refine ⟨min (min ε δ) 1, lt_min (lt_min hε hδ) one_pos, fun t ht p => ?_⟩
    simp only [lt_min_iff] at ht
    obtain ⟨⟨htε, htδ⟩, ht1⟩ := ht
    have hk : k (X.toExtendedBordismB.toBordismB.outCollar (t, p)) =
        X.toExtendedBordismB.toBordismB.outCollar (t, p) := by
      conv_lhs => rw [← hεj (t, p) htε, hm.apply_outRoom (t, p) ht1.le]
    obtain ⟨hs, hf, hc⟩ := hprod t htδ p
    refine ⟨?_, ?_, fun h' h'' => ?_⟩
    · show k _ ∈ (roomPattern X col).support ↔ _
      rw [hk, hs]
    · show k _ ∈ (roomPattern X col).front ↔ _
      rw [hk, hf]
    · refine Eq.trans (congrArg (roomPattern X col).colour (Subtype.ext hk)) (hc (hs.2 h'') h'')

end IsCompositeModel

end FieldTheoryResults.RTDefect

end
