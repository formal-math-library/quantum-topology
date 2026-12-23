/-
The value of closed decorated cobordisms from the graph invariant.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.PartValue
import Canon.Homfly.GraphBasis.Proofs.Theory.Components
import Canon.Homfly.GraphBasis.Proofs.Theory.GraphSubstitution
import Canon.Lemmas.RibbonGraph.CarriesInverse
import Canon.Lemmas.Skein.RibbonSkein.Diffeomorph

/-!
# The value of closed decorated cobordisms

When the invariant of a graph in a connected closed manifold is unique, the invariants of the
parts of a closed decorated cobordism and a power of the anomaly for its weight give a function
of all closed decorated cobordisms, admissible or not: invariant under diffeomorphisms and
multiplicative.

## Main definitions

* `SkeinStructure.GraphBasis.HasUniqueInvariant`: uniqueness of the invariant.
* `SkeinStructure.GraphBasis.closedValue`: the value.

## Main results

* `SkeinStructure.GraphBasis.closedValue_congr`, `closedValue_mul`, `closedValue_one`.
* `SkeinStructure.GraphBasis.exists_closedValue_eq`: the value on connected cobordisms.
-/

open CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning BordismB RibbonGraphB Set Function
  TopologicalSpace TensorCat
open ReshetikhinTuraev (IsGraphInvariant)
open scoped Manifold ContDiff

noncomputable section

universe x w v u

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {E' : Type*} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {o' : Manifold.Orientation I' M'} {T : InManifold C o} {z : k}

/-- An invariant of a graph is one of its image under a diffeomorphism. -/
theorem isGraphInvariant_mapDiffeomorph (h : IsGraphInvariant k θ D T 0 z)
    (f : M ≃ₘ^∞⟮I, I'⟯ M') (hf : o.Preserves o' f) :
    IsGraphInvariant k θ D (T.mapDiffeomorph f hf) 0 z := by
  obtain ⟨hfin, m, L, Tb, φ, Λ, κ, F, hP, hF, rfl⟩ := IsGraphInvariant.exists_presentation_zero h
  exact IsGraphInvariant.of_presentation (IsGraphInvariant.isModular h)
    (IsGraphInvariant.isSimpleObject h) (IsGraphInvariant.sq_eq h) F (hP.comp_diffeomorph f hf) hF

/-- An invariant of the image of a graph under a diffeomorphism is one of the graph. -/
theorem isGraphInvariant_of_mapDiffeomorph (f : M ≃ₘ^∞⟮I, I'⟯ M') (hf : o.Preserves o' f)
    (h : IsGraphInvariant k θ D (T.mapDiffeomorph f hf) 0 z) : IsGraphInvariant k θ D T 0 z := by
  have := isGraphInvariant_mapDiffeomorph h f.symm hf.diffeomorph_symm
  rwa [RibbonSkein.EmbeddedRibbonGraph.mapDiffeomorph_symm_mapDiffeomorph] at this

end Transport

variable (k) in
/-- A graph in a connected closed manifold over space has at most one invariant. -/
def HasUniqueInvariant (θ : 𝟭 C ≅ 𝟭 C) (D : k) : Prop :=
  ∀ (N : ClosedOrientedManifold 3) [ConnectedSpace N.carrier] (T : InManifold C N.orientation)
    (z z' : k), IsGraphInvariant k θ D T 0 z → IsGraphInvariant k θ D T 0 z' → z = z'

variable (k) in
/-- An invariant of a part of a closed cobordism: one of its graph there. -/
def IsPartInvariant (θ : 𝟭 C ≅ 𝟭 C) (D : k) (X : Closed C) (U : Opens X.toBordismB.carrier)
    (z : k) : Prop :=
  ∃ T, X.IsPartGraph U T ∧ IsGraphInvariant k θ D T 0 z

variable (k) in
open scoped Classical in
/-- The chosen invariant of a part, zero where there is none. -/
def partInvariant (θ : 𝟭 C ≅ 𝟭 C) (D : k) (X : Closed C) (U : Opens X.toBordismB.carrier) : k :=
  if h : ∃ z, IsPartInvariant k θ D X U z then h.choose else 0

variable (k) in
/-- The value of a closed decorated cobordism: the power of the anomaly `D / Δ` for its weight
times the invariants of its components. -/
def closedValue (θ : 𝟭 C ≅ 𝟭 C) (D : k) (X : Closed C) : k :=
  componentProduct (partInvariant k θ D) (D / gaussSum k θ (-1)) X

/-- The invariants of parts follow embeddings. -/
theorem followsEmbeddings_partInvariant : FollowsEmbeddings (partInvariant k θ D) := by
  intro M X j hl hinj hor hfig U V hU hV
  obtain ⟨g, hg, hgo⟩ := DecoratedCobordism.exists_diffeomorph_part (U := U) (V := V) hl hinj hor hV
  have hjd : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) j := hl.contMDiff.mdifferentiable (by simp)
  have : Nonempty U := hU.2.nonempty.to_subtype
  obtain ⟨T, hT⟩ := M.exists_isPartGraph U hU.1
  have hT' := hT.mapDiffeomorph hjd hinj hfig hV g hg hgo
  have h : IsPartInvariant k θ D X V = IsPartInvariant k θ D M U := by
    funext z
    refine propext ⟨?_, ?_⟩
    · rintro ⟨T', hT₁, hz⟩
      obtain rfl := hT₁.unique hT'
      exact ⟨T, hT, isGraphInvariant_of_mapDiffeomorph g hgo hz⟩
    · rintro ⟨T₁, hT₁, hz⟩
      obtain rfl := hT₁.unique hT
      exact ⟨_, hT', isGraphInvariant_mapDiffeomorph hz g hgo⟩
  simp only [partInvariant]
  split_ifs with h₁ h₂ h₂
  · congr 1
  · exact absurd (h ▸ h₁) h₂
  · exact absurd (h ▸ h₂) h₁
  · rfl

/-- Diffeomorphic closed cobordisms have one value. -/
theorem closedValue_congr {X X' : Closed C} (h : X.IsDiffeomorphic X') :
    closedValue k θ D X = closedValue k θ D X' :=
  componentProduct_congr followsEmbeddings_partInvariant h

/-- The empty cylinder has the value one. -/
theorem closedValue_one {I : Closed C}
    (h : I.IsMappingCylinder (SurfaceIso.refl DecoratedSurface.empty).toDiffeomorph) :
    closedValue k θ D I = 1 := by
  obtain ⟨ψ, -, -, hw⟩ := h
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  have : IsEmpty I.toBordismB.carrier := ψ.toEquiv.isEmpty
  exact componentProduct_one hw

/-- The values multiply under gluing along the empty surface. -/
theorem closedValue_mul (hδ : D / gaussSum k θ (-1) ≠ 0) {M N X : Closed C}
    (h : M.IsGluing N X) :
    closedValue k θ D X = closedValue k θ D M * closedValue k θ D N :=
  componentProduct_mul followsEmbeddings_partInvariant hδ h

variable (hmod : IsModular k θ) (hS : ∀ X : C, Simple X → IsSimpleObject k X)
  (hD : D ^ 2 = premodularDim k θ) (huniq : HasUniqueInvariant k θ D)

include huniq in
/-- An invariant of a part is the chosen one. -/
theorem partInvariant_eq {X : Closed C} {U : Opens X.toBordismB.carrier}
    (hU : U ∈ componentSet X) {z : k} (h : IsPartInvariant k θ D X U z) :
    partInvariant k θ D X U = z := by
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  rw [partInvariant, dif_pos ⟨z, h⟩]
  obtain ⟨T, hT, hz⟩ := h
  obtain ⟨T', hT', hz'⟩ := (⟨z, T, hT, hz⟩ : ∃ z, IsPartInvariant k θ D X U z).choose_spec
  obtain rfl := hT'.unique hT
  obtain ⟨N, hN, f, hf⟩ := X.toBordismB.exists_partModel U hU.1 hU.2
  exact huniq N _ _ _ (isGraphInvariant_mapDiffeomorph hz' f hf)
    (isGraphInvariant_mapDiffeomorph hz f hf)

include hmod hS hD huniq in
/-- **The value of a connected closed cobordism** is the power of the anomaly for its weight
times the invariant of its graph, which exists. -/
theorem exists_closedValue_eq (X : Closed C) (hc : ConnectedSpace X.toBordismB.carrier) :
    ∃ T : InManifold C X.toBordismB.orientation, X.HasClosedGraph T ∧
      (∃ z, IsGraphInvariant k θ D T 0 z) ∧ ∀ z, IsGraphInvariant k θ D T 0 z →
        closedValue k θ D X = (D / gaussSum k θ (-1)) ^ X.weight * z := by
  have : IsEmpty (DecoratedSurface.empty (C := C)).surface.carrier :=
    DecoratedSurface.isEmpty_surface_empty
  have : Nonempty (⊤ : Opens X.toBordismB.carrier) := hc.toNonempty.map fun x => ⟨x, trivial⟩
  have hU : (⊤ : Opens X.toBordismB.carrier) ∈ componentSet X :=
    ⟨isClosed_univ, isConnected_univ⟩
  let d : (⊤ : Opens X.toBordismB.carrier) ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯
      X.toBordismB.carrier :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, trivial⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      contMDiff_toFun := contMDiff_subtype_val
      contMDiff_invFun := Manifold.contMDiff_opens_iff.2 contMDiff_id }
  have hd : (X.toBordismB.orientation.restrictOpens ⊤).Preserves X.toBordismB.orientation d :=
    X.toBordismB.orientation.restrictOpens_preserves ⊤
  obtain ⟨T, hT⟩ := X.exists_isPartGraph ⊤ hU.1
  obtain ⟨N, hN, f, hf⟩ := X.toBordismB.exists_partModel ⊤ hU.1 hU.2
  obtain ⟨z, hz⟩ := exists_isGraphInvariant hmod hS hD (T.mapDiffeomorph f hf)
  have hz := isGraphInvariant_of_mapDiffeomorph f hf hz
  refine ⟨T.mapDiffeomorph d hd, hT.trans (BordismFigure.part_univ _),
    ⟨z, isGraphInvariant_mapDiffeomorph hz d hd⟩, fun z' hz' => ?_⟩
  rw [closedValue, componentProduct_connected,
    partInvariant_eq huniq hU ⟨T, hT, isGraphInvariant_of_mapDiffeomorph d hd hz'⟩]

end SkeinStructure.GraphBasis

end
