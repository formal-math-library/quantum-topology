import Canon.AlgebraicTopology.TQFT.DijkgraafWitten.Basic
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Manifold3.HalfSpacePlane
import Canon.Lemmas.Manifold3.SlitHalfSpace

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Set Topology
open DijkgraafWitten
open scoped Manifold ContDiff

noncomputable section

universe u v

namespace DijkgraafWittenBasicSanity

section DijkgraafWitten

variable (M : Type u) [TopologicalSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  (hM : (𝓡∂ 3).boundary M = ∅) (o : HQFT.ManifoldOrientation (𝓡∂ 3) M) (x₀ : M)

omit [ConnectedSpace M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] in
/-- Non-instance: a closed `M` has no based boundary components. -/
theorem isEmpty_basedBoundaryComponent (hM₀ : (𝓡∂ 3).boundary M = ∅) :
    IsEmpty (BasedBoundaryComponent M x₀) :=
  ⟨fun B ↦ by simpa [hM₀] using B.range_incl_subset ⟨B.base, rfl⟩⟩

omit [ConnectedSpace M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] in
/-- Non-instance: a based boundary component is a whole component of `∂M`, so two whose ranges
meet have equal ranges (a single point or an arc inside a boundary surface is not one). -/
theorem range_incl_eq_of_nonempty_inter (B₁ B₂ : BasedBoundaryComponent M x₀)
    (h : (range B₁.incl ∩ range B₂.incl).Nonempty) : range B₁.incl = range B₂.incl := by
  obtain ⟨z, h₁, h₂⟩ := h
  rw [B₁.range_incl_eq] at h₁ ⊢
  rw [B₂.range_incl_eq] at h₂ ⊢
  rw [connectedComponentIn_eq h₁, connectedComponentIn_eq h₂]

omit [ConnectedSpace M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] in
/-- The restriction to a boundary component sends `[ℓ]` to `[t · incl ∘ ℓ · t⁻¹]`. -/
theorem restrict_mk (B : BasedBoundaryComponent M x₀) (ℓ : Path B.base B.base) :
    B.restrict (FundamentalGroup.Concat.mk ℓ) = FundamentalGroup.Concat.mk
      (B.tail.trans ((ℓ.map B.incl.continuous).trans B.tail.symm)) := by
  change MulOpposite.op ((FundamentalGroup.fundamentalGroupMulEquivOfPath B.tail).symm
    (FundamentalGroup.mapOfEq B.incl rfl
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)))) = _
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

end DijkgraafWitten

section Components

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {x₀ : M}

/-- A based boundary component is embedded in `M`: its inclusion is injective. A parametrisation
that folds the component, or runs over it twice, is not one. -/
theorem injective_incl (B : BasedBoundaryComponent M x₀) : Function.Injective B.incl :=
  B.isEmbedding_incl.injective

/-- The carrier of a based boundary component is, through the inclusion, a whole connected
component of the boundary `∂M`, up to homeomorphism. -/
theorem nonempty_homeomorph_component (B : BasedBoundaryComponent M x₀) :
    Nonempty (B.carrier ≃ₜ ↥(connectedComponentIn ((𝓡∂ 3).boundary M) (B.incl B.base))) :=
  ⟨B.isEmbedding_incl.toHomeomorph.trans (Homeomorph.setCongr B.range_incl_eq)⟩

end Components

/-! ### The boundary plane of the half-space -/

/-- The point `(0, a, b)` of the half-space `{x | 0 ≤ x 0}` of dimension three. -/
def planePoint (p : ℝ × ℝ) : EuclideanHalfSpace 3 :=
  ⟨EuclideanSpace.single 1 p.1 + EuclideanSpace.single 2 p.2, by simp⟩

/-- The points `(0, a, b)` lie on the boundary of the half-space. -/
theorem planePoint_mem_boundary (p : ℝ × ℝ) :
    planePoint p ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
  rw [Manifold.mem_boundary_euclideanHalfSpace_iff]
  simp [planePoint]

/-- The points `(0, a, b)` depend continuously on `(a, b)`. -/
theorem continuous_planePoint : Continuous planePoint :=
  Continuous.subtype_mk (Continuous.add
    (Continuous.comp (g := WithLp.toLp 2) (f := fun p : ℝ × ℝ => (Pi.single (1 : Fin 3) p.1 : Fin 3 → ℝ))
      (PiLp.continuous_toLp 2 _) ((continuous_single (A := fun _ : Fin 3 => ℝ) 1).comp continuous_fst))
    (Continuous.comp (g := WithLp.toLp 2) (f := fun p : ℝ × ℝ => (Pi.single (2 : Fin 3) p.2 : Fin 3 → ℝ))
      (PiLp.continuous_toLp 2 _) ((continuous_single (A := fun _ : Fin 3 => ℝ) 2).comp continuous_snd))) _

/-- The coordinates `(x 1, x 2)` of a point of the half-space. -/
def planeCoord (x : EuclideanHalfSpace 3) : ℝ × ℝ := (x.1 1, x.1 2)

/-- Reading the coordinates of `(0, a, b)` gives `(a, b)` back. -/
theorem planeCoord_planePoint (p : ℝ × ℝ) : planeCoord (planePoint p) = p := by
  simp [planeCoord, planePoint]

/-- The points `(0, a, b)` are exactly the boundary points of the half-space. -/
theorem range_planePoint : range planePoint = (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
  refine Subset.antisymm (range_subset_iff.2 planePoint_mem_boundary) fun x hx => ?_
  rw [Manifold.mem_boundary_euclideanHalfSpace_iff] at hx
  refine ⟨planeCoord x, Subtype.ext ?_⟩
  ext i
  fin_cases i <;> simp [planePoint, planeCoord, hx]

/-- Example: the boundary plane of the half-space, based at the origin and reached from the
origin by the constant path, is a based boundary component. -/
def halfSpaceBoundary : BasedBoundaryComponent (EuclideanHalfSpace 3) (planePoint 0) where
  carrier := ℝ × ℝ
  base := 0
  incl := ⟨planePoint, continuous_planePoint⟩
  isEmbedding_incl := Function.LeftInverse.isEmbedding (f := planeCoord) planeCoord_planePoint
    (by unfold planeCoord; fun_prop) continuous_planePoint
  range_incl_subset := range_subset_iff.2 planePoint_mem_boundary
  range_incl_eq := by
    change range planePoint = connectedComponentIn _ (planePoint 0)
    rw [← range_planePoint]
    exact ((isPreconnected_range continuous_planePoint).connectedComponentIn
      (mem_range_self 0)).symm
  tail := Path.refl _

/-- The example is the whole boundary of the half-space. -/
theorem range_halfSpaceBoundary_incl :
    range halfSpaceBoundary.incl = (𝓡∂ 3).boundary (EuclideanHalfSpace 3) :=
  range_planePoint

/-- The half-space has one boundary component: the inclusion of every based boundary component
of the half-space covers the whole boundary plane. A single boundary point, or an arc in the
boundary, is not one. -/
theorem range_incl_halfSpace {x₀ : EuclideanHalfSpace 3}
    (B : BasedBoundaryComponent (EuclideanHalfSpace 3) x₀) :
    range B.incl = (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
  have hb : B.incl B.base ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) :=
    B.range_incl_subset (mem_range_self _)
  rw [B.range_incl_eq]
  rw [← range_planePoint] at hb ⊢
  exact (isPreconnected_range continuous_planePoint).connectedComponentIn hb

/-! ### One component of the boundary, and the tail -/

section BoundaryComponent

/-- The boundary plane of the half-space `ℝ³₊`, with a tail from any point `x₀` of the half-space,
is a based boundary component: the base point of the 3-manifold need not lie on the boundary. -/
theorem exists_basedBoundaryComponent_halfSpace (x₀ : EuclideanHalfSpace 3) :
    ∃ B : BasedBoundaryComponent (EuclideanHalfSpace 3) x₀,
      range B.incl = (𝓡∂ 3).boundary (EuclideanHalfSpace 3) :=
  ⟨{ carrier := (𝓡∂ 3).boundary (EuclideanHalfSpace 3)
     pathConnectedSpace :=
       isPathConnected_iff_pathConnectedSpace.1 Manifold3.isPathConnected_boundary_halfSpace
     base := ⟨Manifold3.planePoint 0 0, Manifold3.planePoint_mem_boundary 0 0⟩
     incl := ⟨Subtype.val, continuous_subtype_val⟩
     isEmbedding_incl := IsEmbedding.subtypeVal
     range_incl_subset := by
       rintro _ ⟨y, rfl⟩
       exact y.2
     range_incl_eq := Subtype.range_val.trans (Manifold3.connectedComponentIn_boundary_halfSpace
       (Manifold3.planePoint_mem_boundary 0 0)).symm
     tail := PathConnectedSpace.somePath x₀ _ }, Subtype.range_val⟩

/-- The points of a based boundary component of the half-space have first coordinate `0`: an
interior point such as `(1, 0, 0)` is not on it. -/
theorem incl_val_zero_halfSpace {x₀ : EuclideanHalfSpace 3}
    (B : BasedBoundaryComponent (EuclideanHalfSpace 3) x₀) (y : B.carrier) :
    (B.incl y).val 0 = 0 := by
  have h := B.range_incl_subset (mem_range_self y)
  rw [Manifold3.boundary_euclideanHalfSpace_three] at h
  exact h

/-- The inclusion of a based boundary component of the half-space is a closed embedding: the
projection of the half-space onto its boundary plane, which is continuous and onto the plane, is
not the inclusion of one. -/
theorem isClosedEmbedding_incl_halfSpace {x₀ : EuclideanHalfSpace 3}
    (B : BasedBoundaryComponent (EuclideanHalfSpace 3) x₀) : IsClosedEmbedding B.incl :=
  ⟨B.isEmbedding_incl, by
    rw [range_incl_halfSpace]
    exact Manifold3.isClosed_boundary_halfSpace⟩

/-- The surface of a based boundary component of the half-space is not compact. -/
theorem not_compactSpace_carrier_halfSpace {x₀ : EuclideanHalfSpace 3}
    (B : BasedBoundaryComponent (EuclideanHalfSpace 3) x₀) : ¬ CompactSpace B.carrier := by
  intro h
  have h1 := isCompact_range B.incl.continuous
  rw [range_incl_halfSpace] at h1
  exact Manifold3.not_isCompact_boundary_halfSpace h1

/-- In the disjoint union of two half-spaces, based at a point of the first, the boundary plane
of the first half-space is a based boundary component: one component of the boundary, not the
whole boundary. -/
theorem exists_basedBoundaryComponent_sum (x₀ : EuclideanHalfSpace 3) :
    ∃ B : BasedBoundaryComponent (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3) (Sum.inl x₀),
      range B.incl = Sum.inl '' (𝓡∂ 3).boundary (EuclideanHalfSpace 3) :=
  ⟨{ carrier := (𝓡∂ 3).boundary (EuclideanHalfSpace 3)
     pathConnectedSpace :=
       isPathConnected_iff_pathConnectedSpace.1 Manifold3.isPathConnected_boundary_halfSpace
     base := ⟨Manifold3.planePoint 0 0, Manifold3.planePoint_mem_boundary 0 0⟩
     incl := ⟨fun y ↦ Sum.inl y.1, continuous_inl.comp continuous_subtype_val⟩
     isEmbedding_incl := IsEmbedding.inl.comp IsEmbedding.subtypeVal
     range_incl_subset := by
       rintro _ ⟨y, rfl⟩
       rw [Manifold3.boundary_sum_halfSpace]
       exact Or.inl (mem_image_of_mem _ y.2)
     range_incl_eq :=
       ((range_comp Sum.inl Subtype.val).trans (congrArg _ Subtype.range_val)).trans
         (Manifold3.connectedComponentIn_boundary_sum_inl
           (Manifold3.planePoint_mem_boundary 0 0)).symm
     tail := (PathConnectedSpace.somePath x₀ (Manifold3.planePoint 0 0)).map continuous_inl },
    (range_comp Sum.inl Subtype.val).trans (congrArg _ Subtype.range_val)⟩

/-- In the disjoint union of two half-spaces, based at a point of the first, every based boundary
component is the boundary plane of the first half-space: the tail joins the base point to the
component, so the plane of the second half-space is not one. -/
theorem range_incl_sum {x₀ : EuclideanHalfSpace 3}
    (B : BasedBoundaryComponent (EuclideanHalfSpace 3 ⊕ EuclideanHalfSpace 3) (Sum.inl x₀)) :
    range B.incl = Sum.inl '' (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
  obtain ⟨z, hz⟩ := Manifold3.mem_range_inl_of_path B.tail
  have h := B.range_incl_subset (mem_range_self B.base)
  rw [← hz, Manifold3.boundary_sum_halfSpace] at h
  have hz' : z ∈ (𝓡∂ 3).boundary (EuclideanHalfSpace 3) := by
    rcases h with ⟨w, hw, hwz⟩ | ⟨w, -, hwz⟩
    · exact Sum.inl_injective hwz ▸ hw
    · exact absurd hwz (by simp)
  rw [B.range_incl_eq, ← hz, Manifold3.connectedComponentIn_boundary_sum_inl hz']

end BoundaryComponent

/-! ### A connected 3-manifold with two boundary components -/

section Slit

/-- The half-space `ℝ³₊` without the line `x₀ = x₁ = 0` of its boundary plane, as an open subset
of the half-space: a 3-manifold with boundary. -/
def slitHalfSpace : TopologicalSpace.Opens (EuclideanHalfSpace 3) where
  carrier := {x | x.val 0 ≠ 0 ∨ x.val 1 ≠ 0}
  is_open' := Manifold3.isOpen_slit

/-- For a sign `s`, the points `(0, x₁, x₂)` of the slit half-space with `0 < s * x₁`: one half
of its boundary plane. -/
def slitSide (s : ℝ) : Set slitHalfSpace := {x | x.val.val 0 = 0 ∧ 0 < s * x.val.val 1}

/-- The points of the slit half-space are the points of the half-space off the line
`x₀ = x₁ = 0`. -/
theorem mem_slitHalfSpace_iff (x : EuclideanHalfSpace 3) :
    x ∈ slitHalfSpace ↔ x.val 0 ≠ 0 ∨ x.val 1 ≠ 0 :=
  Iff.rfl

/-- The slit half-space is path-connected. -/
instance pathConnectedSpace_slitHalfSpace : PathConnectedSpace slitHalfSpace :=
  Manifold3.pathConnectedSpace_of_slit mem_slitHalfSpace_iff

/-- In the slit half-space, for every base point, each half `0 < x₁` and `x₁ < 0` of the boundary
plane is the image of a based boundary component. -/
theorem exists_basedBoundaryComponent_slitHalfSpace (x₀ : slitHalfSpace) (s : ℝ) (hs : s ≠ 0) :
    ∃ B : BasedBoundaryComponent slitHalfSpace x₀, range B.incl = slitSide s := by
  obtain ⟨p, hp⟩ := (Manifold3.isPathConnected_slitSide mem_slitHalfSpace_iff hs).nonempty
  exact ⟨{ carrier := slitSide s
           pathConnectedSpace := isPathConnected_iff_pathConnectedSpace.1
             (Manifold3.isPathConnected_slitSide mem_slitHalfSpace_iff hs)
           base := ⟨p, hp⟩
           incl := ⟨Subtype.val, continuous_subtype_val⟩
           isEmbedding_incl := IsEmbedding.subtypeVal
           range_incl_subset := by
             rintro _ ⟨y, rfl⟩
             exact Manifold3.slitSide_subset_boundary s y.2
           range_incl_eq := Subtype.range_val.trans
             (Manifold3.connectedComponentIn_boundary_slit mem_slitHalfSpace_iff hs hp).symm
           tail := PathConnectedSpace.somePath x₀ _ }, Subtype.range_val⟩

/-- In the slit half-space, which is connected, every based boundary component is one of the two
halves of the boundary plane and never the whole boundary: the image is the component of the
boundary through the base point of the surface, not the boundary of the component of the
3-manifold. -/
theorem range_incl_slitHalfSpace {x₀ : slitHalfSpace}
    (B : BasedBoundaryComponent slitHalfSpace x₀) :
    range B.incl = slitSide 1 ∨ range B.incl = slitSide (-1) := by
  have h := B.range_incl_subset (mem_range_self B.base)
  rw [← Manifold3.slitSide_union_slitSide mem_slitHalfSpace_iff] at h
  rw [B.range_incl_eq]
  rcases h with h | h
  · exact Or.inl (Manifold3.connectedComponentIn_boundary_slit mem_slitHalfSpace_iff
      one_ne_zero h)
  · exact Or.inr (Manifold3.connectedComponentIn_boundary_slit mem_slitHalfSpace_iff
      (neg_ne_zero.2 one_ne_zero) h)

/-- One connected 3-manifold can carry several based boundary components, as a cobordism between
two surfaces does: the slit half-space is path-connected, its boundary is the plane `x₀ = 0`
without the line, and at every base point it has two based boundary components whose images are
disjoint and together cover the boundary. -/
theorem exists_two_basedBoundaryComponents_slitHalfSpace (x₀ : slitHalfSpace) :
    PathConnectedSpace slitHalfSpace ∧
      (𝓡∂ 3).boundary slitHalfSpace = {x | x.val.val 0 = 0} ∧
        ∃ B B' : BasedBoundaryComponent slitHalfSpace x₀,
          Disjoint (range B.incl) (range B'.incl) ∧
            range B.incl ∪ range B'.incl = (𝓡∂ 3).boundary slitHalfSpace := by
  obtain ⟨B, hB⟩ := exists_basedBoundaryComponent_slitHalfSpace x₀ 1 one_ne_zero
  obtain ⟨B', hB'⟩ := exists_basedBoundaryComponent_slitHalfSpace x₀ (-1)
    (neg_ne_zero.2 one_ne_zero)
  exact ⟨inferInstance, Manifold3.boundary_opens_halfSpace _, B, B',
    by rw [hB, hB']; exact Manifold3.disjoint_slitSide,
    by rw [hB, hB']; exact Manifold3.slitSide_union_slitSide mem_slitHalfSpace_iff⟩

end Slit

/-! ### Closed surfaces -/

section Closed

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] {x₀ : M}

/-- In a 3-manifold the inclusion of a based boundary component is a closed embedding: the
boundary is closed, and so are its connected components. -/
theorem isClosedEmbedding_incl [IsManifold (𝓡∂ 3) 1 M] (B : BasedBoundaryComponent M x₀) :
    IsClosedEmbedding B.incl := by
  refine ⟨B.isEmbedding_incl, ?_⟩
  have hF : IsClosed ((𝓡∂ 3).boundary M) := (𝓡∂ 3).isClosed_boundary one_ne_zero
  have hb : B.incl B.base ∈ (𝓡∂ 3).boundary M := B.range_incl_subset (mem_range_self _)
  rw [B.range_incl_eq, connectedComponentIn_eq_image hb]
  exact hF.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

/-- In a compact 3-manifold the surface of a based boundary component is compact: it is a closed
surface, as the boundary surfaces of the source are. -/
theorem compactSpace_carrier [IsManifold (𝓡∂ 3) 1 M] [CompactSpace M]
    (B : BasedBoundaryComponent M x₀) : CompactSpace B.carrier :=
  (isClosedEmbedding_incl B).compactSpace

end Closed

end DijkgraafWittenBasicSanity
