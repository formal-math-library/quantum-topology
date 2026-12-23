/-
The exterior of an adequate diagram cut along its all-A state surface is pared.
-/
import Canon.Knot.StateSurface.Proofs.Universal
import Canon.Knot.StateSurfaceGuts.Proofs.Model.DrawingEuler
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Irreducible
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Pared
import Canon.Lemmas.BorderedFloer.SolidTorusManifold
import Canon.Lemmas.SkeinStructure.StateSurface.ComplementConnected
import Canon.Lemmas.TopManifold.EuclideanEmbedding
import Canon.Manifold3.CharacteristicSubmanifold
import Canon.Manifold3.Fibration.Proofs.SideExclusions

/-!
# The cut-open exterior of an adequate diagram

For every all-`A` state surface of a connected `A`-adequate code and every exterior adapted to it,
the cut along the surface exists and gives an incompressible pair. If the circles of the all-`A`
state are no more than the crossings the surface is not contractible, so its boundary circles are
injective on fundamental groups and the cut-open exterior is pared.

## Main results

* `SkeinStructure.StateSurface.exists_isCutAlongSurface_exterior`
* `SkeinStructure.StateSurface.isIncompressiblePair_preimage_exterior`
* `SkeinStructure.StateSurface.isPared_preimage_exterior`
-/

open scoped Manifold unitInterval
open Set Metric Topology Function AlgebraicTopology

noncomputable section

namespace SkeinStructure.StateSurface

section Exterior

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {F E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- The surface without the link deforms onto the surface in an adapted exterior, fixing it. -/
theorem exists_deformation_exterior (h : L.IsExteriorAdaptedTo F E) :
    ∃ (r : C(↥(F \ L.carrier), ↥(Subtype.val ⁻¹' F : Set E)))
      (j : C(↥(Subtype.val ⁻¹' F : Set E), ↥(F \ L.carrier)))
      (K : C(I × ↥(F \ L.carrier), ↥(F \ L.carrier))),
      (∀ s, r (j s) = s) ∧ (∀ y, K (0, y) = y) ∧ (∀ y, K (1, y) = j (r y)) ∧
      ∀ t s, K (t, j s) = j s := by
  obtain ⟨G, hG0, hG1, hGE, hGF, -⟩ := exists_radialPush h
  refine ⟨⟨fun y => ⟨⟨G (1, ⟨y, y.2.2⟩), hG1 _⟩, hGF 1 ⟨y, y.2.2⟩ y.2.1⟩, by fun_prop⟩,
    ⟨fun s => ⟨(s : E), s.2, exterior_subset_compl_carrier h (s : E).2⟩, by fun_prop⟩,
    ⟨fun a => ⟨G (a.1, ⟨a.2, a.2.2.2⟩), hGF a.1 ⟨a.2, a.2.2.2⟩ a.2.2.1, (G _).2⟩, by fun_prop⟩,
    fun s => Subtype.ext (Subtype.ext (congrArg Subtype.val
      (hGE 1 ⟨(s : E), exterior_subset_compl_carrier h (s : E).2⟩ (s : E).2) :)),
    fun y => Subtype.ext (congrArg Subtype.val (hG0 ⟨y, y.2.2⟩) :), fun y => rfl,
    fun t s => Subtype.ext (congrArg Subtype.val
      (hGE t ⟨(s : E), exterior_subset_compl_carrier h (s : E).2⟩ (s : E).2) :)⟩

/-- The surface without the link is homotopy equivalent to the surface in an adapted exterior. -/
theorem nonempty_homotopyEquiv_exterior (h : L.IsExteriorAdaptedTo F E) :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(F \ L.carrier) ↥(Subtype.val ⁻¹' F : Set E)) := by
  obtain ⟨r, j, K, hrj, h0, h1, -⟩ := exists_deformation_exterior h
  refine ⟨⟨r, j, ContinuousMap.Homotopic.symm ⟨⟨K, h0, h1⟩⟩, ?_⟩⟩
  rw [show r.comp j = ContinuousMap.id _ from ContinuousMap.ext hrj]

/-- An exterior adapted to a surface with connected complement is connected off the surface. -/
theorem isConnected_compl_exterior (h : L.IsExteriorAdaptedTo F E) (hF : IsConnected Fᶜ) :
    IsConnected (Subtype.val ⁻¹' F : Set E)ᶜ := by
  obtain ⟨G, -, hG1, hGE, -, hGFc⟩ := exists_radialPush h
  have hsub : Fᶜ ⊆ L.carrierᶜ := fun x hx hxL => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hxL
    exact hx (mem_of_isExteriorAdaptedTo h i hi)
  have : ConnectedSpace ↥(Fᶜ) := isConnected_iff_connectedSpace.1 hF
  let f : ↥(Fᶜ) → E := fun x => ⟨G (1, ⟨x, hsub x.2⟩), hG1 _⟩
  have hf : range f = (Subtype.val ⁻¹' F : Set E)ᶜ := by
    refine Subset.antisymm (range_subset_iff.2 fun x hx => x.2 (hGFc 1 _ hx)) fun e he => ?_
    exact ⟨⟨e, he⟩, Subtype.ext (congrArg Subtype.val (hGE 1 ⟨_, _⟩ e.2) :)⟩
  rw [← hf]
  exact isConnected_range (by fun_prop)

/-- An exterior of a link with a component, cut along a surface, is orientable. -/
theorem nonempty_orientation_of_isCutAlongSurface (h : L.IsExteriorAdaptedTo F E) [Nonempty (Fin n)]
    {X : Type} [TopologicalSpace X] {π : X → E}
    (hπ : Manifold3.IsCutAlongSurface (Subtype.val ⁻¹' F) π) :
    Nonempty (TopManifold.Orientation 3 X) := by
  obtain ⟨-, hX, hcont, -, hinj, hsub, -, -⟩ := hπ
  obtain ⟨i⟩ := ‹Nonempty (Fin n)›
  set v := L i 0
  have hv : v ∉ E := fun hv =>
    exterior_subset_compl_carrier h hv (mem_iUnion.2 ⟨i, mem_range_self _⟩)
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  let st := stereographic' 3 v
  have hsrc : ∀ x, (π x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ st.source := fun x => by
    rw [stereographic'_source]
    exact fun hx => hv
      ((show (π x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = v from hx) ▸ (π x).2)
  let g : ↥(TopManifold.manifoldInterior 3 X) → EuclideanSpace ℝ (Fin 3) := fun x => st (π x)
  have hoff : ∀ x : ↥(TopManifold.manifoldInterior 3 X), (x : X) ∉ π ⁻¹' (Subtype.val ⁻¹' F) :=
    fun x hx => x.2 (hsub hx)
  have hgi : Injective g := fun a b hab =>
    Subtype.ext (hinj (hoff a) (hoff b) (Subtype.ext (st.injOn (hsrc _) (hsrc _) hab)))
  have hgc : Continuous g := st.continuousOn.comp_continuous (by fun_prop) fun x => hsrc x
  obtain ⟨ν⟩ := TopManifold.ROrientation.nonempty_euclideanSpace ℤ 3
  suffices hg : IsOpenEmbedding g by
    obtain ⟨ρ, -⟩ := TopManifold.ROrientation.exists_map_eq g hg ν
    have := hX.2.1
    exact BorderedFloer.SolidTorus.nonempty_orientation_of_rOrientation (fun x =>
      have : Nonempty ↥(TopManifold.manifoldInterior 3 X) := ⟨x⟩
      ⟨hg.toOpenPartialHomeomorph g, mem_univ x⟩) ρ
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hgc hgi ?_
  refine Brouwer.isOpenMap_of_continuous_of_injective rfl (ι := id) continuous_id
    Function.injective_id (fun x => ?_)
    (fun y => ⟨OpenPartialHomeomorph.refl _, mem_univ y⟩) hgc hgi
  have hx : (x : X) ∉ TopManifold.boundary 3 X := x.2
  rcases hX.2.2 x with ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, h0⟩
  · have ho : IsOpen (TopManifold.manifoldInterior 3 X) := by
      have : TopManifold.manifoldInterior 3 X = (TopManifold.boundary 3 X)ᶜ :=
        Set.ext fun y => ⟨fun h => h, fun h => h⟩
      rw [this]
      exact (TopManifold.isClosed_boundary_of_forall_exists_chart
        hX.exists_halfSpace_chart).isOpen_compl
    exact ⟨Φ.subtypeRestr (s := ⟨_, ho⟩) ⟨x⟩, by simpa using hΦ⟩
  · exact absurd ⟨Φ, hΦ, h0⟩ hx

end Exterior

variable {n : ℕ} {P : Diagram.PD} {o : P.Orientation} {D : Diagram.PlaneDiagram n}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}

/-- An adapted exterior of an all-`A` state surface can be cut along it. -/
theorem exists_isCutAlongSurface_exterior (hF : D.IsAllAStateSurface L F)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E) :
    ∃ (X : Type) (_ : TopologicalSpace X) (π : X → E),
      Manifold3.IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F)) π := by
  have hM := isTopologicalManifold_exterior hE
  have := hM.t2Space
  have := compactSpace_exterior hE
  exact ⟨_, inferInstance, _, isCutAlongSurface_proj hM (isClosed_exterior_allAStateSurface hF)
    (exists_sideChart_allAStateSurface hF hE)⟩

/-- The all-`A` state surface of a connected code is connected, with its link. -/
theorem isPreconnected_stereoInv_image (hD : P.Presents o D) (hc : P.IsConnected)
    (hF : D.IsAllAStateSurface L F)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E) :
    IsPreconnected (Knot.stereoInv '' F) := by
  have hpc := (isPathConnected_diff_carrier hD hc hF).2.isConnected.isPreconnected
  refine hpc.subset_closure sdiff_subset fun x hx => ?_
  by_cases hxL : x ∈ L.toSphere.carrier
  swap
  · exact subset_closure ⟨hx, hxL⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 hxL
  obtain ⟨ν, hν, hcore, hdisj, hray, -⟩ := hE
  obtain ⟨u, hu⟩ := hray i
  obtain ⟨⟨z, w⟩, (rfl : w = 0), rfl⟩ := (hcore i).symm ▸ hi
  have hlim : Filter.Tendsto (fun t : ℝ => ν i (z, (t : ℂ) * (u z : ℂ))) (𝓝[Ioc 0 1] 0)
      (𝓝 (ν i (z, 0))) := by
    refine (Continuous.tendsto' ?_ _ _ (by simp)).mono_left nhdsWithin_le_nhds
    exact (hν i).continuous.comp (by fun_prop)
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := left_nhdsWithin_Ioc_neBot zero_lt_one
  refine mem_closure_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht => ?_)
  have hn : ‖(t : ℂ) * (u z : ℂ)‖ = t := by simp [abs_of_pos ht.1, Circle.norm_coe]
  refine ⟨(hu z _ (hn.trans_le ht.2)).2 (by rw [hn]), fun hL => ?_⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 hL
  obtain ⟨q, (hq : q.2 = 0), hqe⟩ := (hcore j).symm ▸ hj
  obtain rfl : j = i := by
    by_contra hji
    exact disjoint_left.1 (hdisj hji) (mem_range_self q) ⟨_, hqe.symm⟩
  rw [(hν j).injective hqe] at hq
  rw [show (t : ℂ) * (u z : ℂ) = 0 from hq, norm_zero] at hn
  exact ht.1.ne hn

/-- The part over the surface of the cut-open exterior is a surface. -/
theorem isTopologicalManifold_preimage_exterior (hF : D.IsAllAStateSurface L F)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E) {X : Type*} [TopologicalSpace X]
    {π : X → E} (hπ : Manifold3.IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F)) π) :
    TopManifold.IsTopologicalManifold 2 ↥(π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) := by
  have hM := isTopologicalManifold_exterior hE
  have := hM.t2Space
  have := compactSpace_exterior hE
  set S : Set E := Subtype.val ⁻¹' (Knot.stereoInv '' F)
  have hS : IsClosed S := isClosed_exterior_allAStateSurface hF
  have hflat := exists_sideChart_allAStateSurface hF hE
  obtain ⟨h, hh⟩ := exists_homeomorph_sideSpace hM hS hflat hπ
  have heq : π ⁻¹' S = h ⁻¹' Manifold3.SideSpace.overSurface S := by
    ext x
    simp [Manifold3.SideSpace.overSurface, hh]
  exact (Manifold3.SideSpace.isTopologicalManifold_overSurface
    (exists_sideChart hM hS hflat) hS).of_homeomorph
      ((h.sets (s := π ⁻¹' S) (t := Manifold3.SideSpace.overSurface S) (by rw [heq])).symm)

/-- **The cut-open exterior is an incompressible pair.** -/
theorem isIncompressiblePair_preimage_exterior (hD : P.Presents o D) (hc : P.IsConnected)
    (hA : P.IsAAdequate) (hF : D.IsAllAStateSurface L F)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E) {X : Type} [TopologicalSpace X]
    {π : X → E} (hπ : Manifold3.IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F)) π) :
    Manifold3.IsIncompressiblePair (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) := by
  have hM := isTopologicalManifold_exterior hE
  have := hM.t2Space
  obtain ⟨hcpt, hX, hcont, -, -, hsub, -, -⟩ := id hπ
  have := hX.2.1
  have := nonempty_fin_of_presents hD hc
  have hS := isClosed_exterior_allAStateSurface (E := E) hF
  obtain ⟨ν, u, T, hν, hcore, hdisj, hray, -, hT, -, hgraph⟩ := exists_boundaryTori hE
  exact ⟨hX, hcpt, nonempty_orientation_of_isCutAlongSurface hE hπ,
    isIrreducible_of_isCutAlongSurface hE (isPreconnected_stereoInv_image hD hc hF hE) hπ,
    hS.preimage hcont, hsub, isTopologicalManifold_preimage_exterior hF hE hπ,
    Guts.isPi1Injective_preimage hS hπ
      (isPi1Injective_and_meridian_of_isAllAStateSurface hc hA hD hF hE hν hcore hdisj hray hT
        hgraph).1⟩

/-- With no more circles than crossings the surface in the exterior is not contractible. -/
theorem not_contractibleSpace_exterior (hD : P.Presents o D) (hc : P.IsConnected)
    (hA : P.IsAAdequate) (hF : D.IsAllAStateSurface L F)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E)
    (hle : Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤ P.numCrossings) :
    ¬ ContractibleSpace ↥(Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E) := fun hS => by
  obtain ⟨e⟩ := nonempty_homotopyEquiv_exterior hE
  have := e.contractibleSpace
  have hid : IsCoveringMap (id : ↥(Knot.stereoInv '' F \ L.toSphere.carrier) → _) :=
    (Homeomorph.refl _).isCoveringMap
  have h1 : ∀ x : ↥(Knot.stereoInv '' F \ L.toSphere.carrier), Nat.card (id ⁻¹' {x}) = 1 :=
    fun x => by simp
  obtain ⟨-, h⟩ := GraphEuler.isHomologyFinite_covering_of_contractible hid h1 one_ne_zero
  obtain ⟨M, -, h'⟩ :=
    exists_eulerCharacteristic_covering_surface hD hc hA hF hid h1 one_ne_zero
  rw [h] at h'
  push_cast at h'
  omega

/-- With no more circles than crossings the graphs in the boundary tori are injective on
fundamental groups in the surface. -/
theorem injective_map_graph (hD : P.Presents o D) (hc : P.IsConnected) (hA : P.IsAAdequate)
    (hF : D.IsAllAStateSurface L F) (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E)
    (hle : Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤ P.numCrossings) {k : ℕ}
    (T : Fin k → C(Circle × Circle, E)) (u : Fin k → C(Circle, Circle))
    (hT : Injective fun q : Fin k × Circle × Circle => T q.1 q.2)
    (hB : TopManifold.boundary 3 E = ⋃ i, range (T i))
    (hgraph : ∀ i, T i ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F)) = {p | p.2 = u i p.1})
    (g : Fin k → C(Circle, (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E)))
    (hg : ∀ i z, (g i z : E) = T i (z, u i z)) (i : Fin k) (z : Circle) :
    Injective (FundamentalGroup.map (g i) z) := by
  have hM := isTopologicalManifold_exterior hE
  have := hM.t2Space
  have := compactSpace_exterior hE
  let S : Set E := Subtype.val ⁻¹' (Knot.stereoInv '' F)
  have hS : IsClosed S := isClosed_exterior_allAStateSurface hF
  have := isCompact_iff_compactSpace.1 hS.isCompact
  have hprop := Manifold3.isProperSubmanifold_of_sideCharts hS
    (exists_sideChart_allAStateSurface hF hE)
  have hS2 := hprop.isTopologicalManifold hM
  have := isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_diff_carrier hD hc hF).2
  have : PathConnectedSpace S := pathConnectedSpace_exterior hE
  have hbd : ∀ x : S, x ∈ Canon.manifoldBoundary 2 S ↔ ∃ j w, g j w = x := fun x => by
    rw [← hS2.boundary_eq_other, hprop.mem_boundary_subtype_iff, hB, mem_iUnion]
    constructor
    · rintro ⟨j, ⟨a, b⟩, hab⟩
      have : (a, b) ∈ T j ⁻¹' S := by
        show T j (a, b) ∈ S
        rw [hab]
        exact x.2
      rw [hgraph] at this
      exact ⟨j, a, Subtype.ext (by rw [hg, ← hab, show b = u j a from this])⟩
    · rintro ⟨j, w, rfl⟩
      exact ⟨j, (w, u j w), (hg j w).symm⟩
  have hgi : ∀ {j j' : Fin k} {w w' : Circle}, g j w = g j' w' → j = j' ∧ w = w' := fun h => by
    have h' := congrArg Subtype.val h
    rw [hg, hg] at h'
    obtain ⟨rfl, h''⟩ := Prod.ext_iff.1 (hT (a₁ := (_, _, _)) (a₂ := (_, _, _)) h')
    exact ⟨rfl, (Prod.ext_iff.1 h'').1⟩
  let g' : Fin k → C(Circle, Canon.manifoldBoundary 2 S) := fun j =>
    ⟨fun w => ⟨g j w, (hbd _).2 ⟨j, w, rfl⟩⟩, by fun_prop⟩
  have hemb : IsEmbedding (g' i) := ((g' i).continuous.isClosedEmbedding fun a b h =>
    (hgi (congrArg Subtype.val h)).2).isEmbedding
  have hclopen : IsClopen (range (g' i)) := by
    refine ⟨(isCompact_range (g' i).continuous).isClosed, isClosed_compl_iff.1 ?_⟩
    rw [show (range (g' i))ᶜ = ⋃ j : {j // j ≠ i}, range (g' j) from Subset.antisymm
      (fun y hy => by
        obtain ⟨j, w, hw⟩ := (hbd _).1 y.2
        exact mem_iUnion.2 ⟨⟨j, fun h => hy ⟨w, Subtype.ext (h ▸ hw)⟩⟩, w, Subtype.ext hw⟩)
      (fun y hy ⟨w, hw⟩ => by
        obtain ⟨j, w', hw'⟩ := mem_iUnion.1 hy
        exact j.2 (hgi (congrArg Subtype.val (hw'.trans hw.symm))).1)]
    exact isClosed_iUnion_of_finite fun j : {j // j ≠ i} =>
      (isCompact_range (g' j).continuous).isClosed
  have hne : ∀ x : S, Nontrivial (FundamentalGroup S x) := by
    intro x
    by_contra hx
    rw [not_nontrivial_iff_subsingleton] at hx
    have : SimplyConnectedSpace S := by
      rw [simply_connected_iff_loops_nullhomotopic]
      refine ⟨inferInstance, fun y γ => ?_⟩
      have := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected
        (X := S) y x).injective.subsingleton
      exact Path.Homotopic.Quotient.eq.1
        (this.elim (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl y))))
    refine not_contractibleSpace_exterior hD hc hA hF hE hle ?_
    refine hS2.toOther.contractibleSpace_of_nullhomotopic_boundary (g i)
      (fun a b h => (hgi h).2) (fun w => (hbd _).2 ⟨i, w, rfl⟩) ?_
      (Canon.nullhomotopic_of_simplyConnectedSpace _)
    convert hclopen.isOpen using 1
    ext y
    exact ⟨fun ⟨w, hw⟩ => ⟨w, Subtype.ext hw⟩, fun ⟨w, hw⟩ => ⟨w, congrArg Subtype.val hw⟩⟩
  let ι : C(Canon.manifoldBoundary 2 S, S) := ⟨Subtype.val, continuous_subtype_val⟩
  intro p q hpq
  refine (Canon.bijective_quotient_map_of_isClopen_range hemb hclopen z z).1
    (hS2.toOther.isPi1Injective_manifoldBoundary_two hne (g' i z) ?_)
  rw [show g i = ι.comp (g' i) from rfl] at hpq
  exact ((Canon.fundamentalGroup_map_comp_apply ι (g' i) z p).symm.trans hpq).trans
    (Canon.fundamentalGroup_map_comp_apply ι (g' i) z q)

/-- **The cut-open exterior is pared** if the circles of the all-`A` state are no more than the
crossings. -/
theorem isPared_preimage_exterior (hD : P.Presents o D) (hc : P.IsConnected)
    (hA : P.IsAAdequate) (hF : D.IsAllAStateSurface L F)
    (hE : L.toSphere.IsExteriorAdaptedTo (Knot.stereoInv '' F) E)
    (hle : Nat.card (P.Circle fun _ : Fin P.numCrossings => false) ≤ P.numCrossings)
    {X : Type} [TopologicalSpace X] [T2Space X] {π : X → E}
    (hπ : Manifold3.IsCutAlongSurface (Subtype.val ⁻¹' (Knot.stereoInv '' F)) π) :
    Guts.IsPared (π ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F))) := by
  obtain ⟨ν, u, T, hν, hcore, hdisj, hray, hEeq, hT, hTinj, hgraph⟩ := exists_boundaryTori hE
  have hM := isTopologicalManifold_exterior hE
  have := hM.t2Space
  have := compactSpace_exterior hE
  have hn : P.numCrossings ≠ 0 := fun h0 => by
    have := contractibleSpace_diff_of_crossingless hD hc h0 hF
    obtain ⟨e⟩ := nonempty_homotopyEquiv_exterior hE
    exact not_contractibleSpace_exterior hD hc hA hF hE hle e.symm.contractibleSpace
  have hB : TopManifold.boundary 3 E = ⋃ i, range (T i) :=
    Tubes.boundary_eq_iUnion_range hν hdisj hEeq hT
  obtain ⟨hinj, hmer⟩ :=
    isPi1Injective_and_meridian_of_isAllAStateSurface hc hA hD hF hE hν hcore hdisj hray hT hgraph
  have hmem : ∀ i z, T i (z, u i z) ∈ (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E) :=
    fun i z => by
      show (z, u i z) ∈ T i ⁻¹' (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E)
      rw [hgraph]
      rfl
  let g : Fin n → C(Circle, (Subtype.val ⁻¹' (Knot.stereoInv '' F) : Set E)) := fun i =>
    ⟨fun z => ⟨T i (z, u i z), hmem i z⟩, by fun_prop⟩
  exact Guts.isPared_preimage hM (isClosed_exterior_allAStateSurface hF)
    (exists_sideChart_allAStateSurface hF hE) hπ
    (isIrreducible_of_isCutAlongSurface hE (isPreconnected_stereoInv_image hD hc hF hE) hπ)
    (isConnected_compl_exterior hE (isPathConnected_compl_stereoInv_surface hF).isConnected)
    hinj T u hTinj hB hgraph g (fun i z => rfl)
    (injective_map_graph hD hc hA hF hE hle T u hTinj hB hgraph g fun i z => rfl)
    fun i s γ δ p hδ h => one_ne_zero (hmer hn i 1 s γ δ p (by simpa using hδ) h)

end SkeinStructure.StateSurface

end
