/-
The parts of a disoriented surface cut open along its seams.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.CutMarks
import Canon.Lemmas.Manifold.InteriorSubset
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.OpenClosedTFT.Marked.Datum
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.Topology.FiniteComponents

/-!
# Regions and seams of a disoriented surface cut open

The components of the surface cut open are the regions, with the same Euler characteristics, and
the arcs and loops along which it is cut are the seams.

## Main definitions and results

* `ClarkMorrisonWalker.SmoothCobordism.Cut.regionEquiv`,
  `ClarkMorrisonWalker.SmoothCobordism.Cut.eulerCharacteristic_regionSet`: the regions.
* `ClarkMorrisonWalker.SmoothCobordism.Cut.seamEquiv`: the seams.
-/

open Set Filter Function Topology Module Manifold Sum
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism.Cut

open OpenClosedTFT

variable {S T : DisorientedSmoothing} {M : SmoothCobordism S T} (C : M.Cut)

theorem glue_intervalEnd_mem_seam (a : C.Arc × Bool) (s : Icc (0 : ℝ) 1) :
    C.glue (C.surface.intervalEnd a s) ∈ M.seam :=
  (C.glue_mem_seam_iff _).2 (.inl ⟨a.1, a.2, s, rfl⟩)

theorem glue_circleEnd_mem_seam (l : C.Loop × Bool) (z : OverHalfSpace 1 Circle) :
    C.glue (C.surface.circleEnd (inl l) z) ∈ M.seam :=
  (C.glue_mem_seam_iff _).2 (.inr ⟨l.1, l.2, z, rfl⟩)

/-- The interior of the surface cut open is off the seams. -/
theorem interior_subset : quarterPlane.interior C.surface.carrier ⊆ (C.glue ⁻¹' M.seam)ᶜ :=
  fun x hx h => by
    refine (quarterPlane.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx ?_
    rcases (C.glue_mem_seam_iff x).1 h with ⟨a, b, s, rfl⟩ | ⟨l, b, z, rfl⟩
    · exact C.surface.intervalEnd_mem_edge _ _
    · exact C.surface.circleEnd_mem_edge _ _

/-- Off the seams the gluing map is an open embedding. -/
theorem isOpenEmbedding_restrict_glue :
    IsOpenEmbedding ((C.glue ⁻¹' M.seam)ᶜ.domRestrict C.glue) := by
  have hopen : IsOpen (C.glue ⁻¹' M.seam)ᶜ :=
    M.isClosed_seam.isOpen_compl.preimage C.continuous_glue
  refine .of_continuous_injective_isOpenMap (C.continuous_glue.comp continuous_subtype_val)
    (fun x y h => Subtype.ext (C.eq_of_glue_eq h x.2)) (isOpenMap_iff_nhds_le.2 fun x => ?_)
  rw [domRestrict_apply, ← (C.isLocalDiffeomorphAt_glue x x.2).map_nhds_eq',
    ← hopen.isOpenEmbedding_subtypeVal.map_nhds_eq, Filter.map_map]
  rfl

/-- Off the seams the gluing map is a homeomorphism. -/
def homeomorphCompl : ↥(C.glue ⁻¹' M.seam)ᶜ ≃ₜ ↥M.seamᶜ :=
  C.isOpenEmbedding_restrict_glue.isEmbedding.toHomeomorph.trans <| .setCongr <| by
    rw [range_domRestrict, ← preimage_compl, image_preimage_eq _ C.surjective_glue]

/-- **The components of the surface cut open are the regions.** -/
def regionEquiv : ConnectedComponents C.surface.carrier ≃ M.Region :=
  (Equiv.ofBijective _ (bijective_connectedComponentsMap_val C.interior_subset)).symm.trans
    C.homeomorphCompl.connectedComponentsEquiv

/-- The component of a point corresponds to the region of its image. -/
theorem regionEquiv_mk (x : C.surface.carrier) (h : C.glue x ∉ M.seam) :
    C.regionEquiv (.mk x) = M.region (C.glue x) h := by
  have h1 : (Equiv.ofBijective _ (bijective_connectedComponentsMap_val C.interior_subset)).symm
      (.mk x) = .mk ⟨x, h⟩ := (Equiv.symm_apply_eq _).2 rfl
  rw [regionEquiv, Equiv.trans_apply, h1]
  rfl

/-- **Regions are homotopy equivalent** to the components of the surface cut open, also without some
of their boundary points. -/
theorem nonempty_homotopyEquiv_regionSet_diff (p : ConnectedComponents C.surface.carrier)
    {B : Set M.carrier} (hB : B ⊆ (𝓡∂ 2).boundary M.carrier) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(M.regionSet (C.regionEquiv p) \ B)
      (C.surface.component p)) := by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_component (A := (C.glue ⁻¹' M.seam)ᶜ \ C.glue ⁻¹' B)
    (fun x hx => ⟨C.interior_subset hx, fun h =>
      (quarterPlane.isInteriorPoint_iff_not_isBoundaryPoint x).1 hx
        (((C.isLocalDiffeomorphAt_glue x (C.interior_subset hx)).isBoundaryPoint_iff
          (by simp)).2 (hB h))⟩) p
  refine ⟨ContinuousMap.HomotopyEquiv.trans (Homeomorph.toHomotopyEquiv (Homeomorph.symm
    ((C.isOpenEmbedding_restrict_glue.isEmbedding.comp (IsEmbedding.inclusion
      (inter_subset_left.trans sdiff_subset))).toHomeomorph.trans (.setCongr ?_)))) e⟩
  ext y
  constructor
  · rintro ⟨⟨x, ⟨hx, hxB⟩, rfl⟩, rfl⟩
    exact ⟨⟨hx, (C.regionEquiv_mk x hx).symm⟩, hxB⟩
  · rintro ⟨⟨hy, h⟩, hyB⟩
    obtain ⟨x, rfl⟩ := C.surjective_glue y
    rw [← C.regionEquiv_mk x hy] at h
    exact ⟨⟨x, ⟨hy, hyB⟩, C.regionEquiv.injective h⟩, rfl⟩

/-- **Regions are homotopy equivalent** to the components of the surface cut open. -/
theorem nonempty_homotopyEquiv_regionSet (p : ConnectedComponents C.surface.carrier) :
    Nonempty (ContinuousMap.HomotopyEquiv (M.regionSet (C.regionEquiv p))
      (C.surface.component p)) := by
  have h := C.nonempty_homotopyEquiv_regionSet_diff p (empty_subset _)
  rwa [sdiff_empty] at h

/-- **Cutting open does not change the Euler characteristics** of the regions. -/
theorem eulerCharacteristic_regionSet (p : ConnectedComponents C.surface.carrier) :
    AlgebraicTopology.eulerCharacteristic (M.regionSet (C.regionEquiv p)) =
      AlgebraicTopology.eulerCharacteristic (C.surface.component p) :=
  (C.nonempty_homotopyEquiv_regionSet p).elim
    AlgebraicTopology.eulerCharacteristic_eq_of_homotopyEquiv

/-- Seam arcs with a common point are equal. -/
theorem eq_of_glue_intervalEnd_eq {a a' : C.Arc × Bool} {s s' : Icc (0 : ℝ) 1}
    (h : C.glue (C.surface.intervalEnd a s) = C.glue (C.surface.intervalEnd a' s')) :
    a.1 = a'.1 := by
  obtain ⟨b, h1⟩ := C.exists_eq_of_glue_eq (a := a'.1) (b := a'.2) h
  exact (Prod.mk.inj (C.intervalEnd_injective (a := a.1) (b := a.2) h1).1).1

/-- Closed seams with a common point are equal. -/
theorem eq_of_glue_circleEnd_eq {l l' : C.Loop × Bool} {z z' : OverHalfSpace 1 Circle}
    (h : C.glue (C.surface.circleEnd (inl l) z) = C.glue (C.surface.circleEnd (inl l') z')) :
    l.1 = l'.1 := by
  have key : ∀ {l l' : C.Loop × Bool} {z z'},
      C.surface.circleEnd (inl l) z = C.surface.circleEnd (inl l') z' → l = l' := fun h => by
    by_contra hl
    exact disjoint_left.1 (C.surface.disjoint_circle fun h => hl (inl_injective h))
      ⟨_, rfl⟩ ⟨_, h.symm⟩
  rcases C.eq_or_of_glue_eq _ _ h with h | ⟨a, b, s, h1, -⟩ | ⟨l₀, b, z₀, h1, h2⟩
  · exact congrArg Prod.fst (key h)
  · exact (disjoint_left.1 (C.surface.disjoint_circle_interval _ _) ⟨_, rfl⟩ ⟨_, h1.symm⟩).elim
  · exact (congrArg Prod.fst (key h1)).trans (congrArg Prod.fst (key h2)).symm

/-- A seam arc does not meet a closed seam. -/
theorem glue_intervalEnd_ne (a : C.Arc × Bool) (s : Icc (0 : ℝ) 1) (l : C.Loop × Bool)
    (z : OverHalfSpace 1 Circle) :
    C.glue (C.surface.intervalEnd a s) ≠ C.glue (C.surface.circleEnd (inl l) z) := fun h => by
  rcases C.eq_or_of_glue_eq _ _ h with h | ⟨a₀, b, r, -, h1⟩ | ⟨l₀, b, z₀, h1, -⟩
  · exact disjoint_left.1 (C.surface.disjoint_circle_interval _ _) ⟨_, rfl⟩ ⟨_, h⟩
  · exact disjoint_left.1 (C.surface.disjoint_circle_interval _ _) ⟨_, rfl⟩ ⟨_, h1.symm⟩
  · exact disjoint_left.1 (C.surface.disjoint_circle_interval _ _) ⟨_, rfl⟩ ⟨_, h1⟩

theorem glue_intervalEnd_eq (a : C.Arc) (b b' : Bool) (s : Icc (0 : ℝ) 1) :
    C.glue (C.surface.intervalEnd (a, b) s) = C.glue (C.surface.intervalEnd (a, b') s) := by
  by_cases h : b = b'
  · rw [h]
  · rw [C.glue_arc, show (!b) = b' by revert h; cases b <;> cases b' <;> simp]

theorem glue_circleEnd_eq (l : C.Loop) (b b' : Bool) (z : OverHalfSpace 1 Circle) :
    C.glue (C.surface.circleEnd (inl (l, b)) z) = C.glue (C.surface.circleEnd (inl (l, b')) z) := by
  by_cases h : b = b'
  · rw [h]
  · rw [C.glue_loop, show (!b) = b' by revert h; cases b <;> cases b' <;> simp]

theorem exists_seamEquiv : ∃ e : C.Arc ⊕ C.Loop ≃ ConnectedComponents M.seam,
    (∀ a b s h, e (inl a) = .mk ⟨C.glue (C.surface.intervalEnd (a, b) s), h⟩) ∧
      ∀ l b z h, e (inr l) = .mk ⟨C.glue (C.surface.circleEnd (inl (l, b)) z), h⟩ := by
  have hcirc : ConnectedSpace (OverHalfSpace 1 Circle) :=
    (OverHalfSpace.diffeomorph 1 Circle ∞).surjective.connectedSpace
      (OverHalfSpace.diffeomorph 1 Circle ∞).continuous
  have hcirc' : CompactSpace (OverHalfSpace 1 Circle) :=
    (OverHalfSpace.diffeomorph 1 Circle ∞).toHomeomorph.compactSpace
  have h1 : ∀ a, Continuous fun s => C.glue (C.surface.intervalEnd (a, true) s) := fun a =>
    C.continuous_glue.comp (C.surface.continuous_intervalEnd _)
  have h2 : ∀ l, Continuous fun z => C.glue (C.surface.circleEnd (inl (l, true)) z) := fun l =>
    C.continuous_glue.comp (C.surface.continuous_circleEnd _)
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv_connectedComponents
    (C := Sum.elim (fun a => range fun s => C.glue (C.surface.intervalEnd (a, true) s))
      fun l => range fun z => C.glue (C.surface.circleEnd (inl (l, true)) z)) (B := M.seam)
    (by
      rintro (a | l)
      · exact isConnected_range (h1 a)
      · exact isConnected_range (h2 l))
    (by
      rintro (a | l)
      · exact (isCompact_range (h1 a)).isClosed
      · exact (isCompact_range (h2 l)).isClosed)
    (by
      rintro (a | l) (a' | l') h <;> refine disjoint_left.2 ?_ <;> rintro _ ⟨s, rfl⟩ ⟨t, h1⟩
      · exact h (congrArg inl (C.eq_of_glue_intervalEnd_eq h1.symm))
      · exact C.glue_intervalEnd_ne _ _ _ _ h1.symm
      · exact C.glue_intervalEnd_ne _ _ _ _ h1
      · exact h (congrArg inr (C.eq_of_glue_circleEnd_eq h1.symm)))
    (by
      refine subset_antisymm (fun y hy => ?_) (iUnion_subset ?_)
      · obtain ⟨x, rfl⟩ := C.surjective_glue y
        rcases (C.glue_mem_seam_iff x).1 hy with ⟨a, b, s, rfl⟩ | ⟨l, b, z, rfl⟩
        · exact mem_iUnion.2 ⟨inl a, s, C.glue_intervalEnd_eq a _ _ s⟩
        · exact mem_iUnion.2 ⟨inr l, z, C.glue_circleEnd_eq l _ _ z⟩
      · rintro (a | l) _ ⟨s, rfl⟩
        · exact C.glue_intervalEnd_mem_seam _ _
        · exact C.glue_circleEnd_mem_seam _ _)
  refine ⟨e, fun a b s h => he (inl a) ⟨_, h⟩ ⟨s, C.glue_intervalEnd_eq a _ _ s⟩,
    fun l b z h => he (inr l) ⟨_, h⟩ ⟨z, C.glue_circleEnd_eq l _ _ z⟩⟩

/-- **The seams** are the arcs and loops along which the surface is cut. -/
def seamEquiv : C.Arc ⊕ C.Loop ≃ ConnectedComponents M.seam :=
  C.exists_seamEquiv.choose

theorem seamEquiv_inl (a : C.Arc) (b : Bool) (s : Icc (0 : ℝ) 1)
    (h : C.glue (C.surface.intervalEnd (a, b) s) ∈ M.seam) :
    C.seamEquiv (inl a) = .mk ⟨C.glue (C.surface.intervalEnd (a, b) s), h⟩ :=
  C.exists_seamEquiv.choose_spec.1 a b s h

theorem seamEquiv_inr (l : C.Loop) (b : Bool) (z : OverHalfSpace 1 Circle)
    (h : C.glue (C.surface.circleEnd (inl (l, b)) z) ∈ M.seam) :
    C.seamEquiv (inr l) = .mk ⟨C.glue (C.surface.circleEnd (inl (l, b)) z), h⟩ :=
  C.exists_seamEquiv.choose_spec.2 l b z h

end ClarkMorrisonWalker.SmoothCobordism.Cut
