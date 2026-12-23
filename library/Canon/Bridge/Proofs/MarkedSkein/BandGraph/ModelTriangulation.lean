/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MarkedSkein.BandGraph.SmoothFaces
import Canon.Bridge.Proofs.MarkedSkein.Irreducible
import Canon.Bridge.Proofs.MarkedSkein.SmoothModel
import Canon.Bridge.Proofs.MullerSkein.Triangulation
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.TopManifold.CollarInterior
import Canon.MarkedSurface.TaggedArc.Realisation
import Canon.Other.Proofs.Lemmas.Manifold.Boundary.ArcParam
import Canon.Other.Proofs.Lemmas.Manifold.EdgeOrientation
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.TopFaces
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.SquareModel
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.Proper
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Skein.MarkedOrderCharacter

/-!
# The triangulation of a smooth model

In a smooth model of a surface in which the inner edges of a realisation of labelled arcs are
smooth diagrams, the triangles of the realisation, smoothed inside, are the faces of an ideal
triangulation. After the orientation of the model is chosen suitably its faces carry the same side
numbers as the triangles.

## Main definitions

* `MarkedSurface.TriangulatedModel R`: a smooth model with such a triangulation.

## Main results

* `MarkedSurface.exists_triangulatedModel`: it exists, and keeps the diagrams of the given model.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- A marked surface with the opposite orientation. -/
abbrev MarkedSurface.reversed (X : MarkedSurface) : MarkedSurface :=
  { X with orientation := -X.orientation }

/-- A pair in the other order is positive for the opposite orientation. -/
lemma MarkedSurface.isPositiveFrame_reversed {X : MarkedSurface} {x : X.carrier}
    {v w : EuclideanSpace ℝ (Fin 2)} (h : X.IsPositiveFrame x w v) :
    X.reversed.IsPositiveFrame x v w := by
  unfold MarkedSurface.IsPositiveFrame at h ⊢
  show Canon.IsPositiveFrame (-X.orientation.orient x) _
  revert h
  generalize X.orientation.orient x = o
  induction o using Module.Ray.ind with | h f hf =>
  rw [isPositiveFrame_rayOfNeZero, isPositiveFrame_neg_rayOfNeZero]
  set c := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)
  have hswap : (fun i => ![w, v] (Fin.cast c i)) =
      (fun i => ![v, w] (Fin.cast c i)) ∘ Equiv.swap (Fin.cast c.symm 0) (Fin.cast c.symm 1) := by
    funext i
    obtain ⟨j, rfl⟩ : ∃ j, Fin.cast c.symm j = i := ⟨Fin.cast c i, by simp⟩
    fin_cases j <;> simp
  rw [hswap, f.map_swap _ (by simp [Fin.ext_iff])]
  exact fun h => by linarith

/-- The turn of the standard triangle named by a flag. -/
def triangleFlip (b : Bool) : EuclideanPlane ≃ₗᵢ[ℝ] EuclideanPlane :=
  bif b then triangleSwap else LinearIsometryEquiv.refl ℝ EuclideanPlane

/-- The turned number of a side. -/
def sideFlip (b : Bool) : Equiv.Perm (Fin 3) :=
  bif b then Equiv.subLeft 2 else Equiv.refl _

lemma triangleFlip_image (b : Bool) :
    MapsTo (triangleFlip b) stdTriangle stdTriangle ∧
      triangleFlip b '' stdTriangleInterior = stdTriangleInterior ∧
      ∀ k, triangleFlip b '' stdTriangleSide k = stdTriangleSide (sideFlip b k) := by
  cases b
  · exact ⟨mapsTo_id _, image_id _, fun k => image_id _⟩
  · refine ⟨mapsTo_triangleSwap.1, subset_antisymm
      (mapsTo_iff_image_subset.1 mapsTo_triangleSwap.2.1) fun z hz =>
        ⟨triangleSwap z, mapsTo_triangleSwap.2.1 hz, ?_⟩, mapsTo_triangleSwap.2.2⟩
    ext i
    fin_cases i <;> simp [triangleFlip, triangleSwap_apply]

/-- The turn runs the sides backwards. -/
lemma triangleSwap_sidePath (k : Fin 3) (s : ℝ) :
    triangleSwap (sidePath (2 - k) s) = sidePath k (1 - s) := by
  refine euclideanPlane_ext ?_ ?_ <;> fin_cases k <;>
    simp [triangleSwap_apply, sidePath, stdTriangleVertex]

end Canon

namespace MarkedSurface

open Surface Canon

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) 1 S] {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*}
  {T : ι → Arc (𝓡∂ 2) M}

/-- A *triangulated model* of a realisation: a smooth marked surface homeomorphic to the surface,
with an ideal triangulation whose edges lie over the edges of the realisation and whose faces lie
over its triangles with the same side numbers, each turned only inside. -/
structure TriangulatedModel (R : Realisation o T) where
  /-- The model. -/
  X : Canon.MarkedSurface
  /-- The homeomorphism onto the surface. -/
  h : X.carrier ≃ₜ S
  image_marked : h '' (X.marked : Set X.carrier) = M
  /-- The triangulation of the model. -/
  U : Canon.IdealTriangulation X
  /-- The edge over each edge of the realisation. -/
  edgeEquiv : ι ⊕ Fin R.segmentCount ≃ Fin U.numEdges
  /-- The face over each triangle of the realisation. -/
  faceEquiv : Fin R.faceCount ≃ Fin U.numFaces
  side_eq : ∀ g k, U.side (faceEquiv g) k = edgeEquiv (R.triangulation.side g k)
  image_inner : ∀ e, h '' (U.edge (edgeEquiv e)).inner =
    Subtype.val '' R.triangulation.edgeSet e
  exists_faceTurn : ∀ g, ∃ ρ : EuclideanPlane → EuclideanPlane, ContinuousOn ρ stdTriangle ∧
    EqOn ρ id (stdTriangle \ stdTriangleInterior) ∧
    MapsTo ρ stdTriangleInterior stdTriangleInterior ∧
    ∀ z ∈ stdTriangle, ∀ hz : planeToTriangle (ρ z) ∈ idealTriangle,
      h (U.face (faceEquiv g) z) = (R.triangulation.faceMap g ⟨_, hz⟩).1

namespace TriangulatedModel

variable {R : Realisation o T} (m : TriangulatedModel R)

/-- An edge of the model is a boundary edge exactly when it lies over a boundary segment. -/
theorem isBoundary_edge_iff (e : ι ⊕ Fin R.segmentCount) :
    (m.U.edge (m.edgeEquiv e)).IsBoundary ↔ e.isRight := by
  rw [← R.isBoundaryEdge_iff, ← m.U.gluing_isBoundaryEdge_iff]
  show Set.ncard {p : Fin m.U.numFaces × Fin 3 | m.U.side p.1 p.2 = m.edgeEquiv e} = 1 ↔ _
  rw [show {p : Fin m.U.numFaces × Fin 3 | m.U.side p.1 p.2 = m.edgeEquiv e} =
      (m.faceEquiv.prodCongr (Equiv.refl (Fin 3))) ''
        {p | R.triangulation.side p.1 p.2 = e} from ?_,
    ncard_image_of_injective _ (Equiv.injective _), ncard_eq_one]
  · exact ⟨fun ⟨p, hp⟩ => ⟨p, (Set.ext_iff.1 hp p).2 rfl, fun q hq => (Set.ext_iff.1 hp q).1 hq⟩,
      fun ⟨p, hp, hu⟩ => ⟨p, Set.ext fun q => ⟨hu q, fun hq => hq ▸ hp⟩⟩⟩
  · ext ⟨f, k⟩
    obtain ⟨g, rfl⟩ := m.faceEquiv.surjective f
    simp [m.side_eq]

end TriangulatedModel

variable [ConnectedSpace S]

/-- **The triangulation of a model.** If the inner edges of a realisation are smooth diagrams in a
model, the realisation has a triangulated model with the same diagrams. -/
theorem exists_triangulatedModel [Finite ι] (R : Realisation o T)
    (hb : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (X : Canon.MarkedSurface) (h : X.carrier ≃ₜ S)
    (hmark : h '' (X.marked : Set X.carrier) = M)
    (hedge : ∀ i, ∃ D : Canon.MarkedSurface.CurveDiagram X, D.numCurves = 1 ∧ D.IsCrossingless ∧
      h '' D.image = closure (Subtype.val '' R.triangulation.edgeSet (Sum.inl i))) :
    ∃ m : TriangulatedModel R, ∀ C : Set S,
      (∃ D : Canon.MarkedSurface.CurveDiagram X, D.numCurves = 1 ∧ D.IsCrossingless ∧
        h '' D.image = C) →
      ∃ D : Canon.MarkedSurface.CurveDiagram m.X, D.numCurves = 1 ∧ D.IsCrossingless ∧
        m.h '' D.image = C := by
  classical
  have := Fintype.ofFinite ι
  have hmem : ∀ x : X.carrier, x ∈ X.marked ↔ h x ∈ M := fun x => by
    rw [← Finset.mem_coe, ← Finset.mem_coe, ← hmark, h.injective.mem_set_image]
  have hbd : ∀ x : X.carrier, x ∈ X.boundary ↔ h x ∈ (𝓡∂ 2).boundary S := fun x => by
    rw [← Canon.manifoldBoundary_eq_boundary, ← image_manifoldBoundary h, h.injective.mem_set_image,
      Canon.manifoldBoundary_eq_boundary]
    rfl
  have hbm : X.BoundaryMarked := fun x hx => (hbd x).2 (hb _ ((hmem x).1 hx))
  -- the realisation on the model
  let e : {x : S // x ∉ M} ≃ₜ X.punctured := h.symm.subtype fun x => by
    show x ∉ M ↔ h.symm x ∈ ((X.marked : Set X.carrier)ᶜ)
    rw [mem_compl_iff, Finset.mem_coe, hmem, h.apply_symm_apply]
  have heval : ∀ y, h (e y : X.carrier) = y.1 := fun y => h.apply_symm_apply _
  set Tr := R.triangulation.congr e with hTr
  have hTE : ∀ l, h '' (Subtype.val '' Tr.edgeSet l) =
      Subtype.val '' R.triangulation.edgeSet l := fun l => by
    rw [hTr, R.triangulation.congr_edgeSet e l, image_image, image_image]
    exact image_congr fun y _ => heval y
  have hTb : ∀ l, Tr.IsBoundaryEdge l ↔ l.isRight = true := R.isBoundaryEdge_iff
  let G : Fin R.faceCount → EuclideanPlane → X.carrier := fun f => Tr.markedFace f
  have hG : ∀ f z (hz : planeToTriangle z ∈ idealTriangle),
      h (G f z) = (R.triangulation.faceMap f ⟨_, hz⟩).1 := fun f z hz => by
    show h (Tr.markedFace f z) = _
    rw [Tr.markedFace_of_mem f hz]
    exact heval _
  have hGface : ∀ f {z}, z ∈ stdTriangleInterior →
      ∃ x : idealTriangle, G f z = (Tr.faceMap f x : X.carrier) ∧
        ∀ i, 0 < (x : Fin 3 → ℝ) i := fun f z hz =>
    ⟨⟨_, planeToTriangle_mem_of_pos (mem_stdTriangleInterior_iff.1 hz)⟩,
      Tr.markedFace_of_mem f _, mem_stdTriangleInterior_iff.1 hz⟩
  have hef : ∀ l f, Disjoint (Subtype.val '' Tr.edgeSet l) (G f '' stdTriangleInterior) := by
    refine fun l f => disjoint_left.2 ?_
    rintro _ ⟨_, ⟨g, k, x, -, hx0, rfl⟩, rfl⟩ ⟨z, hz, hzx⟩
    obtain ⟨y, hy, hypos⟩ := hGface f hz
    rw [hy] at hzx
    rcases Tr.faceMap_eq_faceMap_iff.1 (Subtype.val_injective hzx) with
      ⟨-, rfl⟩ | ⟨i, j, -, -, hi, -⟩
    · exact (hypos _).ne' hx0
    · exact (hypos _).ne' hi
  have hint : ∀ f, MapsTo (G f) stdTriangleInterior (X.interior \ X.marked) := fun f z hz => by
    obtain ⟨y, hy, -⟩ := hGface f hz
    refine ⟨?_, hy ▸ (Tr.faceMap f y).2⟩
    refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hB => ?_
    rw [hy] at hB
    obtain ⟨l, -, hl⟩ := (Tr.coe_mem_boundary_iff _).1 hB
    exact disjoint_left.1 (hef l f) (mem_image_of_mem _ hl) ⟨z, hz, hy⟩
  -- the edges
  have harc : ∀ l, ∃ a : Canon.IdealArc X, a.inner = Subtype.val '' Tr.edgeSet l := by
    rintro (i | b)
    · obtain ⟨D, hn, hD, hDi⟩ := hedge i
      let j : Fin D.numCurves := ⟨0, by omega⟩
      have huniq : ∀ k, k = j := fun k => Fin.ext (by simp only [j]; omega)
      have hcomp : D.component j = D.image :=
        Subset.antisymm (subset_iUnion D.component j)
          (iUnion_subset fun k => by rw [huniq k])
      obtain ⟨⟨⟨γ, -, hγ, hγ0, -, -, -⟩, -⟩, -⟩ := R.isRepresentative i
      have hj : D.isArc j = true := by
        by_contra hf
        rw [Bool.not_eq_true] at hf
        have h0 := (Canon.MarkedSurface.CurveDiagram.component_inter_marked_eq_empty_iff j).2 hf
        have hmc : γ 0 ∈ h '' D.image := hDi.symm ▸ hγ ▸ mem_range_self 0
        obtain ⟨x, hx, hxe⟩ := hmc
        exact eq_empty_iff_forall_notMem.1 h0 x ⟨hcomp ▸ hx, (hmem x).2 (hxe ▸ hγ0)⟩
      have hdom : Canon.MarkedSurface.paramDomain (D.isArc j) = Icc (0 : ℝ) 1 := by
        rw [hj]; rfl
      have hinn : Canon.MarkedSurface.innerDomain (D.isArc j) = Ioo (0 : ℝ) 1 := by
        rw [hj]; rfl
      have hpt : ∀ t ∈ Ioo (0 : ℝ) 1,
          (𝓡∂ 2).IsInteriorPoint (D.curve j t) ∧ D.curve j t ∉ X.marked :=
        fun t ht => D.isTransverse.2.2.2.2.1 j t (hinn ▸ ht)
      have hends := fun b => (D.isTransverse.2.2.2.1 j hj b).1
      let a : Canon.IdealArc X :=
        { toFun := D.curve j
          continuousOn := (hdom ▸ D.isTransverse.2.1 j).continuousOn
          zero_mem := hends false
          one_mem := hends true
          injOn := fun s hs t ht hst => by
            obtain ⟨-, k, hk⟩ := hD j j s (hinn ▸ hs) t (hinn ▸ ht) hst
            have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.1, ht.2]
            have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [hs.2, ht.1]
            rw [Int.cast_lt] at h1 h2
            obtain rfl : k = 0 := by omega
            simpa using hk.symm
          notMem_marked := fun t ht => (hpt t ht).2
          contMDiffOn := (hdom ▸ D.isTransverse.2.1 j).mono Ioo_subset_Icc_self
          immersion := fun t ht h0 => by
            refine D.isTransverse.2.2.1 j t (hdom ▸ Ioo_subset_Icc_self ht) ?_
            rw [Canon.MarkedSurface.curveVelocityWithin, hdom,
              mfderivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
            exact h0
          interior_or_boundary := .inl fun t ht => (hpt t ht).1 }
      refine ⟨a, Set.ext fun x => ⟨?_, ?_⟩⟩
      · rintro ⟨t, ht, rfl⟩
        have hM : h (D.curve j t) ∉ M := fun hM => (hpt t ht).2 ((hmem _).2 hM)
        have hcl : h (D.curve j t) ∈
            closure (Subtype.val '' R.triangulation.edgeSet (Sum.inl i)) :=
          hDi ▸ mem_image_of_mem h (hcomp ▸ ⟨t, hdom ▸ Ioo_subset_Icc_self ht, rfl⟩)
        rw [show h (D.curve j t) = ((⟨_, hM⟩ : {x : S // x ∉ M}) : S) from rfl, ← closure_subtype,
          (R.triangulation.isClosed_edgeSet _).closure_eq] at hcl
        refine ⟨e ⟨_, hM⟩, ?_, h.injective (heval _)⟩
        rw [hTr, R.triangulation.congr_edgeSet e]
        exact mem_image_of_mem _ hcl
      · rintro ⟨y, hy, rfl⟩
        have : h (y : X.carrier) ∈ h '' D.image :=
          hDi ▸ subset_closure ((hTE _).subset (mem_image_of_mem h (mem_image_of_mem _ hy)))
        obtain ⟨t, ht, hte⟩ := hcomp.symm ▸ (h.injective.mem_set_image.1 this)
        rw [hdom] at ht
        refine ⟨t, ?_, hte⟩
        rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h'
        · exact absurd (hte ▸ hends false) y.2
        · exact absurd (hte ▸ hends true) y.2
        · exact h'
    · obtain ⟨f, k, hfk⟩ := Tr.side_surjective (Sum.inr b)
      have hk0 : ∀ t ∈ Icc (0 : ℝ) 1, planeSide k t ∈ stdTriangle := fun t ht => by
        rw [mem_stdTriangle_iff]
        intro i
        rw [planeToTriangle_planeSide]
        unfold sideAt
        split_ifs <;> linarith [ht.1, ht.2]
      have him : (fun t => G f (planeSide k t)) '' Ioo 0 1 =
          Subtype.val '' Tr.edgeSet (Sum.inr b) := by
        rw [← image_image (G f), image_planeSide, ← hfk]
        exact Tr.markedFace_image_side f k
      obtain ⟨a, ha, -⟩ := Canon.MarkedSurface.exists_idealArc_of_boundary_path (γ := fun t => G f (planeSide k t))
        ((Tr.continuousOn_markedFace f).comp
          ((show Continuous (planeSide k) by unfold planeSide; fun_prop).continuousOn) hk0)
        (by
          show Tr.markedFace f (planeSide k 0) ∈ X.marked
          rw [show planeSide k 0 = Canon.stdTriangleVertex k by simp [planeSide],
            Tr.markedFace_vertex]
          exact Tr.markedCorner_mem _)
        (by
          show Tr.markedFace f (planeSide k 1) ∈ X.marked
          rw [show planeSide k 1 = Canon.stdTriangleVertex (k + 1) by simp [planeSide],
            Tr.markedFace_vertex]
          exact Tr.markedCorner_mem _)
        ((Tr.injOn_markedFace_side f k).comp (planeSide_injective k).injOn
          fun t ht => image_planeSide k ▸ mem_image_of_mem _ ht)
        (fun t ht => by
          obtain ⟨x, hx, hxe⟩ := him.subset (mem_image_of_mem _ ht)
          show G f (planeSide k t) ∈ X.boundary \ (X.marked : Set X.carrier)
          rw [show G f (planeSide k t) = (x : X.carrier) from hxe.symm]
          refine ⟨?_, x.2⟩
          exact (Tr.coe_mem_boundary_iff x).2 ⟨_, (hTb _).2 rfl, hx⟩)
      exact ⟨a, ha.trans him⟩
  let eE : Fin (Fintype.card (ι ⊕ Fin R.segmentCount)) ≃ ι ⊕ Fin R.segmentCount :=
    (Fintype.equivFin _).symm
  choose arcAt harcAt using harc
  let a : Fin (Fintype.card (ι ⊕ Fin R.segmentCount)) → Canon.IdealArc X := fun i => arcAt (eE i)
  let side : Fin R.faceCount → Fin 3 → Fin (Fintype.card (ι ⊕ Fin R.segmentCount)) :=
    fun f k => eE.symm (R.triangulation.side f k)
  have ha : ∀ f k, (a (side f k)).inner =
      Subtype.val '' Tr.edgeSet (R.triangulation.side f k) := fun f k => by
    simp only [a, side, eE.apply_symm_apply]
    exact harcAt _
  -- the smooth faces
  choose ρ hρc hρb hρm hρi hρd using fun f =>
    exists_smooth_triangle_reparametrisation (S := X) (G := G f) (Tr.continuousOn_markedFace f)
      (fun z hz w hw hzw => (Tr.eq_of_markedFace_eq hz
        (planeToTriangle_mem_of_pos (mem_stdTriangleInterior_iff.1 hw)) hzw).2)
      fun z hz => (hint f hz).1
  let g : Fin R.faceCount → EuclideanPlane → X.carrier := fun f => G f ∘ ρ f
  have hgc : ∀ f, ContinuousOn (g f) stdTriangle := fun f =>
    (Tr.continuousOn_markedFace f).comp (hρc f) (hρm f)
  have hgi : ∀ f, InjOn (g f) stdTriangleInterior := fun f z hz w hw hzw =>
    (hρi f).injOn hz hw (Tr.eq_of_markedFace_eq ((hρi f).mapsTo hz)
      (planeToTriangle_mem_of_pos (mem_stdTriangleInterior_iff.1 ((hρi f).mapsTo hw))) hzw).2
  have hgim : ∀ f, g f '' stdTriangleInterior = G f '' stdTriangleInterior := fun f => by
    simp only [g, image_comp, (hρi f).image_eq]
  have hgs : ∀ f k, BijOn (g f) (stdTriangleSide k) (a (side f k)).inner := fun f k => by
    rw [ha]
    refine BijOn.congr (f₁ := G f) ?_ fun z hz => ?_
    · show BijOn (G f) _ (Subtype.val '' Tr.edgeSet (Tr.side f k))
      rw [← Tr.markedFace_image_side]
      exact (Tr.injOn_markedFace_side f k).bijOn_image
    · exact congrArg (G f) (hρb f (stdTriangleSide_subset_boundary k hz)).symm
  have hτ : ∀ f, ∃ b : Bool, ∀ z ∈ stdTriangleInterior,
      X.IsPositiveFrame (g f (triangleFlip b z))
        (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (g f ∘ triangleFlip b) z
          (EuclideanSpace.single 0 (1 : ℝ)))
        (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (g f ∘ triangleFlip b) z
          (EuclideanSpace.single 1 (1 : ℝ))) := fun f => by
    obtain ⟨τ, rfl | rfl, hτ⟩ := exists_positive_triangle (g := g f) (hρd f)
    exacts [⟨false, hτ⟩, ⟨true, hτ⟩]
  choose b hbpos using hτ
  have hee : Pairwise fun i j => Disjoint (a i).inner (a j).inner := fun i j hij => by
    show Disjoint (arcAt (eE i)).inner (arcAt (eE j)).inner
    rw [harcAt, harcAt]
    exact (Tr.edgeSet_disjoint (eE.injective.ne hij)).image Subtype.val_injective.injOn
      (subset_univ _) (subset_univ _)
  have hff : Pairwise fun f f' => Disjoint (g f '' stdTriangleInterior)
      (g f' '' stdTriangleInterior) := fun f f' hne => by
    show Disjoint _ _
    rw [hgim, hgim]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, hwz⟩
    exact hne (Tr.eq_of_markedFace_eq hz
      (planeToTriangle_mem_of_pos (mem_stdTriangleInterior_iff.1 hw)) hwz.symm).1
  have heg : ∀ i f, Disjoint (a i).inner (g f '' stdTriangleInterior) := fun i f => by
    show Disjoint (arcAt (eE i)).inner _
    rw [hgim, harcAt]
    exact hef _ f
  have hcov : ∀ x, x ∈ X.marked ∨ (∃ i, x ∈ (a i).inner) ∨
      ∃ f, x ∈ g f '' stdTriangleInterior := fun x => by
    by_cases hx : x ∈ X.marked
    · exact .inl hx
    obtain ⟨f, y, hy⟩ := Tr.exists_faceMap_eq ⟨x, hx⟩
    by_cases hpos : ∀ i, 0 < (y : Fin 3 → ℝ) i
    · refine .inr (.inr ⟨f, ?_⟩)
      rw [hgim]
      let p : EuclideanPlane := !₂[(y : Fin 3 → ℝ) 1, (y : Fin 3 → ℝ) 2]
      have hp : planeToTriangle p = y := by
        funext i
        have := idealTriangle_sum y.2 0
        fin_cases i <;> simp [p, planeToTriangle] at this ⊢
        linarith
      refine ⟨p, mem_stdTriangleInterior_iff.2 (hp ▸ hpos), ?_⟩
      show Tr.markedFace f p = x
      rw [Tr.markedFace_of_mem f (hp ▸ y.2),
        show (⟨planeToTriangle p, hp ▸ y.2⟩ : idealTriangle) = y from Subtype.ext hp, hy]
    · push Not at hpos
      obtain ⟨i, hi⟩ := hpos
      obtain ⟨k, hk⟩ := exists_side_of_eq_zero (le_antisymm hi (idealTriangle_nonneg y.2 i))
      refine .inr (.inl ⟨side f k, ?_⟩)
      rw [ha]
      exact ⟨⟨x, hx⟩, ⟨f, k, y, rfl, hk, hy⟩, rfl⟩
  have hside : ∀ (c : Fin R.faceCount → Bool) f k,
      BijOn (g f ∘ triangleFlip (c f)) (stdTriangleSide k) (a (side f (sideFlip (c f) k))).inner :=
    fun c f k => (hgs f (sideFlip (c f) k)).comp
      ((triangleFlip_image (c f)).2.2 k ▸ ((triangleFlip (c f)).injective.injOn.bijOn_image :
        BijOn (triangleFlip (c f)) (stdTriangleSide k) (triangleFlip (c f) '' stdTriangleSide k)))
  have hcount : ∀ (c : Fin R.faceCount → Bool) i,
      {p : Fin R.faceCount × Fin 3 | side p.1 (sideFlip (c p.1) p.2) = i}.ncard =
        {p : Fin R.faceCount × Fin 3 | Tr.side p.1 p.2 = eE i}.ncard := fun c i => by
    refine ncard_congr (fun p _ => (p.1, sideFlip (c p.1) p.2))
      (fun p hp => eE.symm_apply_eq.1 hp) (fun p q _ _ hpq => ?_) fun p hp => ?_
    · obtain ⟨h₁, h₂⟩ := Prod.mk.inj hpq
      exact Prod.ext h₁ ((sideFlip (c p.1)).injective (by rw [h₂, h₁]))
    · refine ⟨(p.1, (sideFlip (c p.1)).symm p.2), ?_, by simp⟩
      show eE.symm (R.triangulation.side p.1 (sideFlip (c p.1) ((sideFlip (c p.1)).symm p.2))) = i
      rw [Equiv.apply_symm_apply]
      exact eE.symm_apply_eq.2 hp
  have hbdry : ∀ i, ((a i).IsBoundary → Tr.IsBoundaryEdge (eE i)) ∧
      ((a i).IsInterior → ¬Tr.IsBoundaryEdge (eE i)) := fun i => by
    refine ⟨fun hI => (Tr.forall_coe_mem_boundary_iff _).1 fun x hx =>
      hI ((harcAt (eE i)).symm ▸ mem_image_of_mem _ hx), fun hI hB => ?_⟩
    obtain ⟨x, hx⟩ := Tr.edgeSet_nonempty (eE i)
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hI ((harcAt (eE i)).symm ▸ mem_image_of_mem _ hx))
      ((Tr.forall_coe_mem_boundary_iff _).2 hB x hx)
  have hturn : ∀ c : Bool, MapsTo (triangleFlip c) stdTriangleInterior stdTriangleInterior :=
    fun c => mapsTo_iff_image_subset.2 (triangleFlip_image c).2.1.le
  have hgd : ∀ f c, ∀ z ∈ stdTriangleInterior,
      IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) ∞ (g f ∘ triangleFlip c) z :=
    fun f c z hz => IsLocalDiffeomorphAt.comp (K := 𝓡∂ 2) (P := X.carrier)
      ((triangleFlip c).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z)
      (hρd f _ (hturn c hz))
  have hgm : ∀ f c, ∀ z ∈ stdTriangleInterior, (g f ∘ triangleFlip c) z ∉ X.marked :=
    fun f c z hz => (hint f ((hρi f).mapsTo (hturn c hz))).2
  have himg : ∀ f c, (g f ∘ triangleFlip c) '' stdTriangleInterior =
      g f '' stdTriangleInterior := fun f c => by rw [image_comp, (triangleFlip_image c).2.1]
  let U₀ : Canon.IdealTriangulation X := IdealTriangulation.ofSmoothFaces a
    (fun f k => side f (sideFlip (b f) k)) (fun f => g f ∘ triangleFlip (b f))
    (fun f => (hgc f).comp (triangleFlip (b f)).continuous.continuousOn (triangleFlip_image _).1)
    (fun f => (hgi f).comp (triangleFlip (b f)).injective.injOn (hturn _))
    (fun f => hgd f (b f)) hbpos (hside b) (fun f => hgm f (b f)) hee
    (fun f f' hne => by show Disjoint _ _; rw [himg, himg]; exact hff hne) (fun i f => himg f _ ▸ heg i f)
    (fun x => by simpa only [himg] using hcov x)
    (fun i hI => (hcount b i).trans ((Tr.ncard_sides _).1 ((hbdry i).1 hI)))
    (fun i hI => (hcount b i).trans ((Tr.ncard_sides _).2 ((hbdry i).2 hI)))
  -- neighbouring faces turn alike
  have hmix : ∀ p q : Fin R.faceCount × Fin 3, p ≠ q →
      R.triangulation.side p.1 p.2 = R.triangulation.side q.1 q.2 →
      b p.1 = false → b q.1 = true → False := by
    rintro ⟨f, k⟩ ⟨f', l⟩ hne hs hf hf'
    have hne' : (f, k) ≠ (f', 2 - l) := fun hh => by
      obtain ⟨rfl, -⟩ := Prod.mk.inj hh
      exact Bool.false_ne_true (hf.symm.trans hf')
    have hsU : U₀.side f k = U₀.side f' (2 - l) := by
      show side f (sideFlip (b f) k) = side f' (sideFlip (b f') (2 - l))
      rw [hf, hf']
      show eE.symm _ = eE.symm (R.triangulation.side f' (2 - (2 - l)))
      rw [sub_sub_cancel]
      exact congrArg eE.symm hs
    obtain ⟨φ, hφc, hφm, hφe, hφs, hφd⟩ := U₀.exists_side_parameter_monotone f k
    obtain ⟨χ, hχc, hχm, hχe, hχs, hχd⟩ := U₀.exists_side_parameter_monotone f' (2 - l)
    have key := U₀.parameter_eq_of_side_eq (p := (f, k)) (q := (f', 2 - l)) hne' hsU hφc hφm hφe
      hφs hφd hχc hχm hχe hχs hχd
    have hsame : EqOn φ χ (Ioo (0 : ℝ) 1) := fun s hsI => by
      refine (U₀.edge (U₀.side f k)).injOn (hφm hsI) (hχm hsI) ?_
      have hs' : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hsI.2], by linarith [hsI.1]⟩
      have hkm : sidePath k s ∈ stdTriangle \ stdTriangleInterior :=
        stdTriangleSide_subset_boundary k (sidePath_image k ▸ mem_image_of_mem _ hsI)
      have hlm : sidePath l (1 - s) ∈ stdTriangle \ stdTriangleInterior :=
        stdTriangleSide_subset_boundary l (sidePath_image l ▸ mem_image_of_mem _ hs')
      rw [hφe s (Ioo_subset_Icc_self hsI),
        show U₀.edge (U₀.side f k) (χ s) = U₀.edge (U₀.side f' (2 - l)) (χ s) by rw [hsU],
        hχe s (Ioo_subset_Icc_self hsI)]
      show g f (triangleFlip (b f) (sidePath k s)) =
        g f' (triangleFlip (b f') (sidePath (2 - l) s))
      rw [hf, hf']
      show G f (ρ f (sidePath k s)) = G f' (ρ f' (triangleSwap (sidePath (2 - l) s)))
      rw [triangleSwap_sidePath, hρb f hkm, hρb f' hlm]
      show Tr.markedFace f (planeSide k s) = Tr.markedFace f' (planeSide l (1 - s))
      rw [Tr.markedFace_of_mem f (IdealTriangulation.planeSide_mem k hsI),
        Tr.markedFace_of_mem f' (IdealTriangulation.planeSide_mem l hs')]
      refine congrArg Subtype.val (Tr.faceMap_eq_faceMap_iff.2 (.inr ⟨k, l, hne, hs, ?_⟩))
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [planeToTriangle_planeSide]
    have h0 := hsame.of_subset_closure hφc hχc Ioo_subset_Icc_self
      (closure_Ioo (zero_ne_one' ℝ)).ge (left_mem_Icc.2 zero_le_one)
    rcases hχd with ⟨-, e₀, e₁⟩ | ⟨-, e₀, e₁⟩ <;> rw [key, e₀, e₁] at h0 <;> norm_num at h0
  have hglue : ∀ p q : (_ : Fin R.faceCount) × idealTriangle,
      SideGlued R.triangulation.side p q → b p.1 = b q.1 := fun p q ⟨k, l, hne, hs, _⟩ => by
    by_contra hb'
    rcases Bool.eq_false_or_eq_true (b p.1) with hp | hp <;>
      rcases Bool.eq_false_or_eq_true (b q.1) with hq | hq
    · exact hb' (hp.trans hq.symm)
    · exact hmix (q.1, l) (p.1, k) (Ne.symm hne) hs.symm hq hp
    · exact hmix (p.1, k) (q.1, l) hne hs hp hq
    · exact hb' (hp.trans hq.symm)
  obtain ⟨β, hβ⟩ : ∃ β : Bool, ∀ f, b f = β := by
    rcases isEmpty_or_nonempty (Fin R.faceCount) with hF | ⟨⟨f₀⟩⟩
    · exact ⟨false, fun f => isEmptyElim f⟩
    refine ⟨b f₀, fun f => ?_⟩
    let F : X.punctured → Bool := fun x =>
      Quot.lift (fun p : (_ : Fin R.faceCount) × idealTriangle => b p.1) hglue
        (Tr.toHomeomorph.symm x)
    have hFc : Continuous F := (continuous_quot_lift hglue
      (continuous_sigma fun i => (continuous_const : Continuous fun _ : idealTriangle => b i))).comp Tr.toHomeomorph.symm.continuous
    have hFf : ∀ f x, F (Tr.faceMap f x) = b f := fun f x => by
      show Quot.lift _ hglue (Tr.toHomeomorph.symm (Tr.toHomeomorph _)) = _
      rw [Homeomorph.symm_apply_apply]
      rfl
    have hX : TopManifold.IsTopologicalManifold 2 X.carrier := by
      have := X.secondCountableTopology_carrier
      exact TopManifold.IsTopologicalManifold.of_chartedSpace
    have : ConnectedSpace X.carrier := h.symm.surjective.connectedSpace h.symm.continuous
    have hP : IsPreconnected ((Subtype.val : X.punctured → X.carrier) ⁻¹' X.interior) := by
      have hsub : X.interior ⊆ range (Subtype.val : X.punctured → X.carrier) := fun x hx =>
        ⟨⟨x, fun hm => (𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left hx (hbm hm)⟩, rfl⟩
      have hpre := TopManifold.isPreconnected_compl_boundary hX
      rw [TopManifold.boundary_eq_modelBoundary, ModelWithCorners.compl_boundary] at hpre
      exact hpre.preimage_of_isOpenMap Subtype.val_injective
        X.punctured.isOpen.isOpenMap_subtype_val hsub
    obtain ⟨z₀, hz₀⟩ : stdTriangleInterior.Nonempty :=
      ⟨EuclideanSpace.single (0 : Fin 2) (1 / 4) + EuclideanSpace.single (1 : Fin 2) (1 / 4), by
        norm_num [stdTriangleInterior]⟩
    have hin : ∀ f, ∃ x, F x = b f ∧ (x : X.carrier) ∈ X.interior := fun f => by
      obtain ⟨y, hy, -⟩ := hGface f hz₀
      exact ⟨Tr.faceMap f y, hFf f y, hy ▸ (hint f hz₀).1⟩
    obtain ⟨x, hx, hxi⟩ := hin f
    obtain ⟨x₀, hx₀, hxi₀⟩ := hin f₀
    exact hx.symm.trans ((hP.constant hFc.continuousOn hxi hxi₀).trans hx₀)
  -- the triangulation with the side numbers of the realisation
  have hfin : ∀ (Y : Canon.MarkedSurface) (hY : Y.carrier ≃ₜ S)
      (U : Canon.IdealTriangulation Y) (hm : hY '' (Y.marked : Set Y.carrier) = M)
      (σ : ι ⊕ Fin R.segmentCount ≃ Fin U.numEdges) (φ : Fin R.faceCount ≃ Fin U.numFaces)
      (j : Y.carrier → X.carrier), (∀ y, hY y = h (j y)) →
      (∀ l, j '' (U.edge (σ l)).inner = Subtype.val '' Tr.edgeSet l) →
      (∀ f k, U.side (φ f) k = σ (R.triangulation.side f k)) →
      (∀ f, ∀ z, j (U.face (φ f) z) = g f z) →
      ∃ m : TriangulatedModel R, m.X = Y ∧ HEq m.h hY := by
    intro Y hY U hm σ φ j hj hinner hsd hface
    refine ⟨⟨Y, hY, hm, U, σ, φ, hsd, fun l => ?_, fun f => ⟨ρ f, hρc f, hρb f,
      (hρi f).mapsTo, fun z _ hz => ?_⟩⟩, rfl, HEq.rfl⟩
    · rw [← hTE, ← hinner, image_image]
      exact image_congr fun y _ => hj y
    · rw [hj, hface]
      exact hG f _ hz
  rcases β with _ | _
  · obtain ⟨m, hmX, hmh⟩ := hfin X h U₀ hmark eE.symm (Equiv.refl _) id (fun _ => rfl)
      (fun l => by
        rw [image_id]
        show (arcAt (eE (eE.symm l))).inner = _
        rw [eE.apply_symm_apply, harcAt])
      (fun f k => by
        show side f (sideFlip (b f) k) = _
        rw [hβ f]
        rfl)
      (fun f z => by
        show g f (triangleFlip (b f) z) = _
        rw [hβ f]
        rfl)
    refine ⟨m, ?_⟩
    obtain ⟨X', h', hm', U', σ', φ', h1, h2, h3⟩ := m
    subst hmX
    subst hmh
    exact fun C hC => hC
  -- all faces are turned over: turn the model over
  have hswap : ∀ f, ∀ z ∈ stdTriangleInterior, X.reversed.IsPositiveFrame (g f z)
      (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (g f) z (EuclideanSpace.single 0 (1 : ℝ)))
      (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (g f) z (EuclideanSpace.single 1 (1 : ℝ))) := by
    intro f z hz
    have hz' := mapsTo_triangleSwap.2.1 hz
    have hp := hbpos f _ hz'
    rw [hβ f] at hp
    have hzz : triangleSwap (triangleSwap z) = z := by
      ext i
      fin_cases i <;> simp [triangleSwap_apply]
    have hd : ∀ i : Fin 2, mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (g f ∘ triangleSwap)
        (triangleSwap z) (EuclideanSpace.single i (1 : ℝ)) =
          mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (g f) z
            (EuclideanSpace.single (Equiv.swap 0 1 i) (1 : ℝ)) := fun i => by
      have hc : HasMFDerivAt 𝓘(ℝ, EuclideanPlane) 𝓘(ℝ, EuclideanPlane) triangleSwap
          (triangleSwap z)
          (triangleSwap.toContinuousLinearEquiv : EuclideanPlane →L[ℝ] EuclideanPlane) :=
        hasMFDerivAt_iff_hasFDerivAt.2 triangleSwap.toContinuousLinearEquiv.hasFDerivAt
      have hgz : MDifferentiableAt 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (g f)
          (triangleSwap (triangleSwap z)) := by
        rw [hzz]
        exact (hρd f z hz).mdifferentiableAt (by simp)
      rw [(hgz.hasMFDerivAt.comp _ hc).mfderiv, hzz]
      have hsw : triangleSwap (EuclideanSpace.single i (1 : ℝ)) =
          EuclideanSpace.single (Equiv.swap 0 1 i) (1 : ℝ) := by
        ext l
        show (EuclideanSpace.single i (1 : ℝ) : EuclideanPlane) (Equiv.swap 0 1 l) = _
        fin_cases i <;> fin_cases l <;> simp
      exact congrArg (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (g f) z) hsw
    refine Canon.MarkedSurface.isPositiveFrame_reversed ?_
    change X.IsPositiveFrame (g f (triangleSwap (triangleSwap z)))
      (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (g f ∘ triangleSwap) (triangleSwap z)
        (EuclideanSpace.single 0 (1 : ℝ)))
      (mfderiv 𝓘(ℝ, EuclideanPlane) (𝓡∂ 2) (g f ∘ triangleSwap) (triangleSwap z)
        (EuclideanSpace.single 1 (1 : ℝ))) at hp
    rw [hzz, hd 0, hd 1, Equiv.swap_apply_left, Equiv.swap_apply_right] at hp
    exact hp
  let a' : Fin (Fintype.card (ι ⊕ Fin R.segmentCount)) → Canon.IdealArc X.reversed := fun i =>
    { toFun := (a i).toFun
      continuousOn := (a i).continuousOn
      zero_mem := (a i).zero_mem
      one_mem := (a i).one_mem
      injOn := (a i).injOn
      notMem_marked := (a i).notMem_marked
      contMDiffOn := (a i).contMDiffOn
      immersion := (a i).immersion
      interior_or_boundary := (a i).interior_or_boundary }
  let U₁ : Canon.IdealTriangulation X.reversed := IdealTriangulation.ofSmoothFaces a' side g hgc hgi
    (fun f z hz => hρd f z hz) hswap hgs (fun f z hz => (hint f ((hρi f).mapsTo hz)).2) hee
    hff heg hcov
    (fun i hI => (hcount (fun _ => false) i).trans ((Tr.ncard_sides _).1 ((hbdry i).1 hI)))
    (fun i hI => (hcount (fun _ => false) i).trans ((Tr.ncard_sides _).2 ((hbdry i).2 hI)))
  obtain ⟨m, hmX, hmh⟩ := hfin X.reversed h U₁ hmark eE.symm (Equiv.refl _) id (fun _ => rfl)
    (fun l => by
      rw [image_id]
      show (arcAt (eE (eE.symm l))).inner = _
      rw [eE.apply_symm_apply, harcAt])
    (fun f k => rfl) (fun f z => rfl)
  refine ⟨m, ?_⟩
  obtain ⟨X', h', hm', U', σ', φ', h1, h2, h3⟩ := m
  subst hmX
  subst hmh
  rintro C ⟨D, hn, hD, hC⟩
  exact ⟨⟨D.numCurves, D.isArc, D.curve, D.isTransverse⟩, hn, hD, hC⟩

end MarkedSurface

end
