/-
Families of tori in a manifold in space and their closed pieces.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.PieceClosures
import Canon.Diagram.MoveBound.Proofs.Tower.Tori.CutPieces
import Canon.Bridge.Proofs.Manifold3.EssentialSurface
import Canon.Bridge.Proofs.Surface.Saturation
import Canon.Lemmas.LowDimensionalTopology.Tower.ManifoldFrontier
import Canon.Other.Proofs.Lemmas.Manifold.Interior.Connected

/-!
# Refining a family of tori

The interior of the closed piece of a component of the complement of tori in space is inside the
component, so the component is geometric when the closed piece is.  An inner torus of a closed
piece is incompressible in the manifold, as closed pieces are injective on fundamental groups, and
the closed pieces of the larger family in it are those of the piece cut at the torus.

## Main definitions

* `LowDimensionalTopology.Tower.IsTorusFamily`: disjoint two-sided incompressible tori.

## Main results

* `LowDimensionalTopology.Tower.interior_closedPiece_subset`.
* `LowDimensionalTopology.Tower.isGeometricAt_of_closedPiece`.
* `LowDimensionalTopology.Tower.isTorusFamily_insert`, `LowDimensionalTopology.Tower.closure_component_insert`.
* `LowDimensionalTopology.Tower.isTorusFamily_biUnion`: refinements of different components add up.
-/

open Set Topology TopManifold
open scoped Manifold ContDiff

noncomputable section

namespace LowDimensionalTopology.Tower

open Manifold3.GeometricDecompositionReduction (IsGeometricAt)

/-- Finitely many disjoint two-sided incompressible tori. -/
def IsTorusFamily {X : Type*} [TopologicalSpace X] (𝒰 : Set (Set X)) : Prop :=
  𝒰.Finite ∧ 𝒰.PairwiseDisjoint id ∧
    ∀ T ∈ 𝒰, Nonempty (T ≃ₜ Circle × Circle) ∧ Manifold3.IsTwoSided T ∧
      Manifold3.IsIncompressible T

/-- The middle of a band about a torus injective on fundamental groups is a two-sided
incompressible torus. -/
theorem torus_of_band {X : Type} [TopologicalSpace X] (hX : IsTopologicalManifold 3 X)
    {c : (Circle × Circle) × ℝ → X} (hc : IsOpenEmbedding c)
    (hinj : Canon.IsPi1Injective (range fun k => c (k, 0))) :
    Nonempty (↥(range fun k => c (k, 0)) ≃ₜ Circle × Circle) ∧
      Manifold3.IsTwoSided (range fun k => c (k, 0)) ∧
      Manifold3.IsIncompressible (range fun k => c (k, 0)) := by
  have := hX.t2Space
  let e : Circle × Circle ≃ₜ ↥(range fun k => c (k, 0)) :=
    (hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph
  exact ⟨⟨e.symm⟩, Manifold3.isTwoSided_range_of_isOpenEmbedding_real hc,
    (Manifold3.isLoopIncompressible_of_isPi1Injective
      (isTopologicalManifold_torus.of_homeomorph e) hinj).isIncompressible_of_torus hX ⟨e.symm⟩⟩

variable {M : Set (EuclideanSpace ℝ (Fin 3))} {𝒰 : Set (Set M)}

/-- A torus of a family has a band in the interior of the manifold. -/
theorem IsTorusFamily.exists_band (hc : IsCompact M) (hman : IsTopologicalManifold 3 M)
    (h𝒰 : IsTorusFamily 𝒰) {T : Set M} (hT : T ∈ 𝒰) :
    ∃ c : (Circle × Circle) × ℝ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding c ∧
      range (fun k => c (k, 0)) = Subtype.val '' T ∧ range c ⊆ interior M := by
  obtain ⟨cs, -⟩ := Manifold3.exists_smoothStructure_halfSpace hman
  let := cs
  obtain ⟨d, hd, hdi, hdT⟩ := Manifold3.GeometricDecompositionSmoothing.exists_collar
    (h𝒰.2.2 T hT).1.some (h𝒰.2.2 T hT).2.1 isOpen_univ (subset_univ T)
  have hdis : Disjoint (range d) (boundary 3 M) := by
    rw [TopManifold.boundary_eq_modelBoundary, ← ModelWithCorners.compl_interior]
    exact disjoint_compl_right.mono_left (hdi.trans inter_subset_right)
  have hop := isOpenEmbedding_val_comp hc.isClosed hman hd hdis
  refine ⟨_, hop, ?_, interior_maximal (range_subset_iff.2 fun p => (d p).2) hop.isOpen_range⟩
  rw [← hdT, ← range_comp]
  rfl

/-- The union of a family is closed. -/
theorem IsTorusFamily.isClosed_sUnion (hc : IsCompact M) (h𝒰 : IsTorusFamily 𝒰) :
    IsClosed (⋃₀ 𝒰) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hc
  refine (h𝒰.1.isCompact_sUnion fun T hT => ?_).isClosed
  exact isCompact_iff_compactSpace.2 (h𝒰.2.2 T hT).1.some.symm.compactSpace

/-- **The inside of a closed piece** is inside its component. -/
theorem interior_closedPiece_subset (hc : IsCompact M) (hman : IsTopologicalManifold 3 M)
    (h𝒰 : IsTorusFamily 𝒰) {x : M} (hx : x ∉ ⋃₀ 𝒰) :
    interior (closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒰)ᶜ x)) ⊆
      Subtype.val '' connectedComponentIn (⋃₀ 𝒰)ᶜ x := by
  intro z hz
  obtain ⟨w, hw, rfl⟩ := (closure_val_image hc.isClosed _).subset (interior_subset hz)
  refine ⟨w, ?_, rfl⟩
  suffices hwA : w ∉ ⋃₀ 𝒰 from
    (connectedComponentIn_eq_of_mem_closure hx hw hwA).subset (mem_connectedComponentIn hwA)
  rintro ⟨T, hT, hwT⟩
  obtain ⟨c, hce, hcT, -⟩ := h𝒰.exists_band hc hman hT
  refine disjoint_left.1 (disjoint_interior_closure_middle hce
    (isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn)
    (fun k => ?_)) hz (hcT.superset ⟨w, hwT, rfl⟩)
  rintro ⟨v, hv, hve⟩
  obtain ⟨u, hu, hue⟩ := hcT.subset ⟨k, rfl⟩
  exact connectedComponentIn_subset _ _ hv
    ⟨T, hT, by rwa [Subtype.ext (hve.trans hue.symm) (a2 := u)]⟩

/-- **A component is geometric when its closure is.** -/
theorem isGeometricAt_of_closedPiece (hc : IsCompact M) (hconn : IsConnected M)
    (hman : IsTopologicalManifold 3 M) (hirr : Manifold3.IsIrreducible M)
    (htor : ∀ z ∈ frontier M, Nonempty (connectedComponentIn (frontier M) z ≃ₜ Circle × Circle))
    (h𝒰 : IsTorusFamily 𝒰) {x : M} (hx : x ∉ ⋃₀ 𝒰) {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : P = closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒰)ᶜ x))
    (h : Nonempty (Manifold3.SeifertFibration P) ∨
      ∃ S : Hyperbolic.CompleteStructure ↥(boundary 3 P)ᶜ, S.volume < ⊤) :
    IsGeometricAt (⋃₀ 𝒰) x := by
  obtain ⟨hPc, -, -, hPm, -⟩ :=
    piece_closure_component hc hconn hman hirr htor h𝒰.1 h𝒰.2.1 h𝒰.2.2 hx hP
  have hin : interior P ⊆ Subtype.val '' connectedComponentIn (⋃₀ 𝒰)ᶜ x :=
    hP ▸ interior_closedPiece_subset hc hman h𝒰 hx
  have := hman.locallyPathConnectedSpace
  have hopen : IsOpen (connectedComponentIn (⋃₀ 𝒰)ᶜ x) :=
    (h𝒰.isClosed_sUnion hc).isOpen_compl.connectedComponentIn
  have hbd : ∀ z : P, z ∈ boundary 3 P ↔ (z : EuclideanSpace ℝ (Fin 3)) ∉ interior P := fun z => by
    rw [boundary_eq_preimage_frontier hPm]
    exact ⟨fun h => h.2, fun h => ⟨subset_closure z.2, h⟩⟩
  have hbM : ∀ z : M, z ∈ boundary 3 M ↔ (z : EuclideanSpace ℝ (Fin 3)) ∉ interior M := fun z => by
    rw [boundary_eq_preimage_frontier hman]
    exact ⟨fun h => h.2, fun h => ⟨subset_closure z.2, h⟩⟩
  set C := connectedComponentIn (⋃₀ 𝒰)ᶜ x with hC
  have hsub : Subtype.val '' C ⊆ P := hP ▸ subset_closure
  have hPM : P ⊆ M := hP ▸ closure_minimal (Subtype.coe_image_subset _ _) hc.isClosed
  have hback : ∀ {z : M}, z ∈ C → (z : EuclideanSpace ℝ (Fin 3)) ∈ interior M →
      (z : EuclideanSpace ℝ (Fin 3)) ∈ interior P := fun {z} hz hzi => by
    obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1 hopen
    refine interior_maximal (fun y hy => hsub ⟨⟨y, interior_subset hy.2⟩, hOC.subset hy.1, rfl⟩)
      (hO.inter isOpen_interior) ⟨hOC.superset hz, hzi⟩
  rcases h with ⟨⟨F⟩⟩ | ⟨S, -⟩
  · left
    -- the tori in the closure make a union of fibres
    set A : Set P := Subtype.val ⁻¹' (Subtype.val '' ⋃₀ 𝒰) with hA
    have hAcl : IsClosed A := by
      refine IsClosed.preimage continuous_subtype_val ?_
      exact hc.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ (h𝒰.isClosed_sUnion hc)
    have hAB : ∀ z ∈ A, z ∈ boundary 3 P := by
      rintro z ⟨w, hw, hwz⟩
      refine (hbd z).2 fun hzi => ?_
      obtain ⟨v, hv, hvz⟩ := hin hzi
      exact connectedComponentIn_subset _ _ hv (Subtype.ext (hvz.trans hwz.symm) ▸ hw)
    have hAint : ∀ z ∈ A, (z : EuclideanSpace ℝ (Fin 3)) ∈ interior M := by
      rintro z ⟨w, ⟨T, hT, hwT⟩, hwz⟩
      obtain ⟨c, -, hcT, hci⟩ := h𝒰.exists_band hc hman hT
      obtain ⟨k, hk⟩ := hcT.superset ⟨w, hwT, hwz⟩
      exact hk ▸ hci ⟨_, rfl⟩
    have hcover : boundary 3 P ⊆ A ∪ Subtype.val ⁻¹' (interior M)ᶜ := fun z hz => by
      by_cases hzi : (z : EuclideanSpace ℝ (Fin 3)) ∈ interior M
      · refine Or.inl ?_
        by_contra hzA
        obtain ⟨w, hw, hwz⟩ := (closure_val_image hc.isClosed _).subset (hP.subset z.2)
        have hwA : w ∉ ⋃₀ 𝒰 := fun hh => hzA ⟨w, hh, hwz⟩
        have hwC : w ∈ C :=
          (connectedComponentIn_eq_of_mem_closure hx hw hwA).subset (mem_connectedComponentIn hwA)
        exact (hbd z).1 hz (hwz ▸ hback hwC (hwz ▸ hzi))
      · exact Or.inr hzi
    have hsat : ∀ a ∈ A, ∀ b, F.fibres.r a b → b ∈ A := by
      intro a ha b hab
      rcases isPreconnected_iff_subset_of_disjoint_closed.1 (F.isConnected_fibre a).isPreconnected
        A _ hAcl (isOpen_interior.isClosed_compl.preimage continuous_subtype_val)
        (fun z hz => hcover (F.mem_boundary_of_rel (hAB a ha) hz))
        (eq_empty_of_forall_notMem fun z hz => hz.2.2 (hAint z hz.2.1)) with h | h
      · exact h (F.fibres.symm hab)
      · exact absurd (hAint a ha) (h (F.fibres.refl a))
    have hmem : ∀ z : ↥Aᶜ, (⟨z.1.1, hPM z.1.2⟩ : M) ∈ C := fun z => by
      obtain ⟨w, hw, hwz⟩ := (closure_val_image hc.isClosed _).subset (hP.subset z.1.2)
      have hwA : w ∉ ⋃₀ 𝒰 := fun hh => z.2 ⟨w, hh, hwz⟩
      rw [show (⟨z.1.1, hPM z.1.2⟩ : M) = w from Subtype.ext hwz.symm]
      exact (connectedComponentIn_eq_of_mem_closure hx hw hwA).subset (mem_connectedComponentIn hwA)
    have hinv : ∀ w : C, (⟨w.1.1, hsub ⟨w.1, w.2, rfl⟩⟩ : P) ∈ Aᶜ := fun w ⟨v, hv, hvw⟩ =>
      connectedComponentIn_subset _ _ w.2 (Subtype.ext hvw ▸ hv)
    let e : ↥Aᶜ ≃ₜ C :=
      { toFun := fun z => ⟨⟨z.1.1, hPM z.1.2⟩, hmem z⟩
        invFun := fun w => ⟨⟨w.1.1, hsub ⟨w.1, w.2, rfl⟩⟩, hinv w⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨(F.restrictCompl _ hAcl hsat).map e⟩
  · right
    have hto : ∀ z : ↥(C \ boundary 3 M),
        (⟨z.1.1, hsub ⟨z.1, z.2.1, rfl⟩⟩ : P) ∈ (boundary 3 P)ᶜ := fun z hz =>
      (hbd _).1 hz (hback z.2.1 (not_not.1 fun hn => z.2.2 ((hbM _).2 hn)))
    have hinv : ∀ w : ↥(boundary 3 P)ᶜ,
        (⟨w.1.1, hPM w.1.2⟩ : M) ∈ C \ boundary 3 M := fun w => by
      have hw : (w.1 : EuclideanSpace ℝ (Fin 3)) ∈ interior P :=
        not_not.1 fun hn => w.2 ((hbd _).2 hn)
      refine ⟨?_, fun hm => (hbM _).1 hm (interior_mono hPM hw)⟩
      obtain ⟨v, hv, hvw⟩ := hin hw
      rwa [show (⟨w.1.1, hPM w.1.2⟩ : M) = v from Subtype.ext hvw.symm]
    let e : ↥(C \ boundary 3 M) ≃ₜ ↥(boundary 3 P)ᶜ :=
      { toFun := fun z => ⟨⟨z.1.1, hsub ⟨z.1, z.2.1, rfl⟩⟩, hto z⟩
        invFun := fun w => ⟨⟨w.1.1, hPM w.1.2⟩, hinv w⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨{ S with homeomorph := e.trans S.homeomorph }⟩

/-- **An inner torus of a closed piece** joins the family. -/
theorem isTorusFamily_insert (hc : IsCompact M) (hconn : IsConnected M)
    (hman : IsTopologicalManifold 3 M) (h𝒰 : IsTorusFamily 𝒰) {x : M} (hx : x ∉ ⋃₀ 𝒰)
    {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : P = closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒰)ᶜ x))
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hTP : T ⊆ interior P)
    (hT : NormalSurfaces.TorusUniqueness.IsInnerTorus (Subtype.val ⁻¹' T : Set P))
    (hPm : IsTopologicalManifold 3 P) :
    IsTorusFamily (insert (Subtype.val ⁻¹' T) 𝒰) ∧
      (Subtype.val ⁻¹' T : Set M) ⊆ connectedComponentIn (⋃₀ 𝒰)ᶜ x := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hc
  have hPcl : IsClosed P := hP ▸ isClosed_closure
  have hPM : P ⊆ M := hP ▸ closure_minimal (Subtype.coe_image_subset _ _) hc.isClosed
  have hsub : (Subtype.val ⁻¹' T : Set M) ⊆ connectedComponentIn (⋃₀ 𝒰)ᶜ x := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := interior_closedPiece_subset hc hman h𝒰 hx (hP ▸ hTP hz)
    rwa [← Subtype.ext hwz]
  obtain ⟨⟨c, hce, hci, hcT⟩, hinj⟩ := hT
  -- the band in the manifold
  have hdis : Disjoint (range c) (boundary 3 P) := by
    rw [hPm.boundary_eq_other]
    exact disjoint_left.2 fun z hz hb => hb (hci hz)
  have hop := isOpenEmbedding_val_comp hPcl hPm hce hdis
  let d : (Circle × Circle) × ℝ → M := fun p => ⟨c p, hPM (c p).2⟩
  have hd : IsOpenEmbedding d :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap (hop.continuous.subtype_mk _)
      (fun p q h => hop.injective (Subtype.ext_iff.1 h :)) fun W hW =>
        isOpen_induced_iff.2 ⟨_, hop.isOpenMap W hW, by
          ext z
          exact ⟨fun ⟨p, hp, hpz⟩ => ⟨p, hp, Subtype.ext hpz⟩,
            fun ⟨p, hp, hpz⟩ => ⟨p, hp, congrArg Subtype.val hpz⟩⟩⟩
  have hdT : range (fun k => d (k, 0)) = (Subtype.val ⁻¹' T : Set M) := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact hcT.subset ⟨k, rfl⟩
    · intro hz
      have hzP : (z : EuclideanSpace ℝ (Fin 3)) ∈ P := interior_subset (hTP hz)
      obtain ⟨k, hk⟩ := hcT.superset (show (⟨z, hzP⟩ : P) ∈ Subtype.val ⁻¹' T from hz)
      exact ⟨k, Subtype.ext (congrArg Subtype.val hk :)⟩
  -- closed pieces are injective
  have hret := hP ▸ discsRetreat_closure_component hc hconn hman h𝒰.1 h𝒰.2.1 h𝒰.2.2 hx
  have hd' : Canon.IsPi1Injective (range fun k => d (k, 0)) := by
    refine (injective_fundamentalGroup_map_iff_nullhomotopic ⟨Subtype.val, _⟩).2 fun f hf => ?_
    let φ : C(↥(range fun k => d (k, 0)), ↥(Subtype.val ⁻¹' T : Set P)) :=
      ⟨fun z => ⟨⟨z.1.1, interior_subset (hTP (hdT.subset z.2))⟩, hdT.subset z.2⟩, by fun_prop⟩
    let ψ : C(↥(Subtype.val ⁻¹' T : Set P), ↥(range fun k => d (k, 0))) :=
      ⟨fun z => ⟨⟨z.1.1, hPM z.1.2⟩, hdT.superset z.2⟩, by fun_prop⟩
    have hP0 := hret.nullhomotopic
      (((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(Subtype.val ⁻¹' T : Set P), P)).comp
        (φ.comp f)))
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(range fun k => d (k, 0)), M)).comp f)
      (fun _ => rfl) hf
    have h1 := (injective_fundamentalGroup_map_iff_nullhomotopic _).1 hinj (φ.comp f) hP0
    have h2 := h1.comp_right ψ
    rwa [show ψ.comp (φ.comp f) = f from ContinuousMap.ext fun z => rfl] at h2
  refine ⟨⟨h𝒰.1.insert _, h𝒰.2.1.insert fun U hU _ => ?_, ?_⟩, hsub⟩
  · exact disjoint_left.2 fun z hz hzU => connectedComponentIn_subset _ _ (hsub hz) ⟨U, hU, hzU⟩
  · rintro U (rfl | hU)
    · exact hdT ▸ torus_of_band hman hd hd'
    · exact h𝒰.2.2 U hU

/-- **The pieces of the larger family** in a closed piece are those of the piece cut at the new
torus. -/
theorem closure_component_insert (hc : IsCompact M) (hman : IsTopologicalManifold 3 M)
    (h𝒰 : IsTorusFamily 𝒰) {x : M} (hx : x ∉ ⋃₀ 𝒰) {P : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : P = closure (Subtype.val '' connectedComponentIn (⋃₀ 𝒰)ᶜ x)) (hPc : IsConnected P)
    (hPm : IsTopologicalManifold 3 P) (hPi : Manifold3.IsIrreducible P)
    (hPt : ∀ z ∈ frontier P, Nonempty (connectedComponentIn (frontier P) z ≃ₜ Circle × Circle))
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hTP : T ⊆ interior P)
    (hT : NormalSurfaces.TorusUniqueness.IsInnerTorus (Subtype.val ⁻¹' T : Set P)) {z : M}
    (hz : z ∈ connectedComponentIn (⋃₀ 𝒰)ᶜ x) (hzT : (z : EuclideanSpace ℝ (Fin 3)) ∉ T) :
    closure (Subtype.val '' connectedComponentIn (⋃₀ insert (Subtype.val ⁻¹' T) 𝒰)ᶜ z) =
      closure (connectedComponentIn (P \ T) z) := by
  have : CompactSpace M := isCompact_iff_compactSpace.1 hc
  have hPcl : IsClosed P := hP ▸ isClosed_closure
  have hsub : Subtype.val '' connectedComponentIn (⋃₀ 𝒰)ᶜ x ⊆ P := hP ▸ subset_closure
  have hPM : P ⊆ M := hP ▸ closure_minimal (Subtype.coe_image_subset _ _) hc.isClosed
  have hPcpt : IsCompact P := hc.of_isClosed_subset hPcl hPM
  set 𝒰' := insert (Subtype.val ⁻¹' T) 𝒰
  have hzA : z ∉ ⋃₀ 𝒰' := by
    rintro ⟨U, rfl | hU, hzU⟩
    · exact hzT hzU
    · exact connectedComponentIn_subset _ _ hz ⟨U, hU, hzU⟩
  have hzP : (z : EuclideanSpace ℝ (Fin 3)) ∈ P := hsub ⟨z, hz, rfl⟩
  set K := connectedComponentIn (P \ T) (z : EuclideanSpace ℝ (Fin 3)) with hK
  have hC'C : connectedComponentIn (⋃₀ 𝒰')ᶜ z ⊆ connectedComponentIn (⋃₀ 𝒰)ᶜ x := by
    rw [connectedComponentIn_eq hz]
    exact connectedComponentIn_mono _ (compl_subset_compl.2 (sUnion_mono (subset_insert _ _)))
  have hC'K : Subtype.val '' connectedComponentIn (⋃₀ 𝒰')ᶜ z ⊆ K :=
    (isPreconnected_connectedComponentIn.image _
      continuous_subtype_val.continuousOn).subset_connectedComponentIn
      ⟨z, mem_connectedComponentIn hzA, rfl⟩ (by
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨hsub ⟨w, hC'C hw, rfl⟩, fun hwT => connectedComponentIn_subset _ _ hw
          ⟨_, mem_insert _ _, hwT⟩⟩)
  refine (closure_mono hC'K).antisymm ?_
  -- the piece of the cut
  obtain ⟨⟨c, hce, hci, hcT⟩, hinj⟩ := hT
  have hdis : Disjoint (range c) (boundary 3 P) := by
    rw [hPm.boundary_eq_other]
    exact disjoint_left.2 fun w hw hb => hb (hci hw)
  have hop := isOpenEmbedding_val_comp hPcl hPm hce hdis
  have htori := torus_of_band hPm hce (hcT.symm ▸ hinj)
  rw [hcT] at htori
  have hzT' : (⟨z, hzP⟩ : P) ∉ ⋃₀ {(Subtype.val ⁻¹' T : Set P)} := by simpa using hzT
  obtain ⟨hQc, hQconn, -, hQm, -⟩ := piece_closure_component hPcpt hPc hPm hPi hPt
    (finite_singleton (Subtype.val ⁻¹' T : Set P)) (pairwiseDisjoint_singleton _ _)
    (by simpa using htori) hzT' rfl
  have hKeq : Subtype.val '' connectedComponentIn (⋃₀ {(Subtype.val ⁻¹' T : Set P)})ᶜ ⟨z, hzP⟩ =
      K := by
    rw [Manifold3.image_connectedComponentIn_of_isEmbedding IsEmbedding.subtypeVal hzT', hK]
    congr 1
    ext w
    simp
  rw [hKeq] at hQc hQconn hQm
  -- its inside is one component
  have hQP : closure K ⊆ P :=
    closure_minimal ((connectedComponentIn_subset _ _).trans sdiff_subset) hPcl
  have hI : interior (closure K) ⊆ Subtype.val '' (⋃₀ 𝒰')ᶜ := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := interior_closedPiece_subset hc hman h𝒰 hx (hP ▸ interior_mono hQP hy)
    refine ⟨w, ?_, rfl⟩
    rintro ⟨U, rfl | hU, hwU⟩
    · refine disjoint_left.1 (disjoint_interior_closure_middle hop
        (K := K) isPreconnected_connectedComponentIn fun k hk => ?_) hy ?_
      · exact (connectedComponentIn_subset _ _ hk).2 (hcT.subset ⟨k, rfl⟩)
      · obtain ⟨k, hk⟩ := hcT.superset (show (⟨w, hQP (interior_subset hy)⟩ : P) ∈
          Subtype.val ⁻¹' T from hwU)
        exact ⟨k, congrArg Subtype.val hk⟩
    · exact connectedComponentIn_subset _ _ hw ⟨U, hU, hwU⟩
  have hQo : Canon.IsTopologicalManifoldWithBoundary 3 ↥(closure K) := hQm.toOther
  have hQint : Canon.manifoldInterior 3 ↥(closure K) = Subtype.val ⁻¹' interior (closure K) := by
    have hb := boundary_eq_preimage_frontier hQm
    rw [hQm.boundary_eq_other] at hb
    rw [← compl_compl (Canon.manifoldInterior 3 ↥(closure K)),
      show (Canon.manifoldInterior 3 ↥(closure K))ᶜ = Canon.manifoldBoundary 3 ↥(closure K)
        from rfl, hb]
    ext w
    simp [isClosed_closure.frontier_eq]
  have himg : Subtype.val '' (Subtype.val ⁻¹' interior (closure K) : Set ↥(closure K)) =
      interior (closure K) :=
    image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact interior_subset)
  have : PreconnectedSpace ↥(closure K) :=
    isPreconnected_iff_preconnectedSpace.1 hQconn.isPreconnected
  have hIconn : IsPreconnected (interior (closure K)) := by
    have := hQo.isPreconnected_manifoldInterior.image _ continuous_subtype_val.continuousOn
    rwa [hQint, himg] at this
  -- it meets the component
  have := hman.locallyPathConnectedSpace
  have hTcl : IsClosed T := by
    have hTr : Subtype.val '' (Subtype.val ⁻¹' T : Set P) = T :=
      image_preimage_eq_of_subset (by rw [Subtype.range_coe]; exact hTP.trans interior_subset)
    rw [← hTr, ← hcT, ← range_comp]
    exact (isCompact_range (hop.continuous.comp (by fun_prop :
      Continuous fun k : Circle × Circle => (k, (0 : ℝ))))).isClosed
  have hA'cl : IsClosed (⋃₀ 𝒰') := by
    rw [sUnion_insert]
    exact (hTcl.preimage continuous_subtype_val).union (h𝒰.isClosed_sUnion hc)
  obtain ⟨w, hwO, hwi⟩ := (hman.toOther.dense_manifoldInterior.inter_open_nonempty _
    hA'cl.isOpen_compl.connectedComponentIn ⟨z, mem_connectedComponentIn hzA⟩)
  have hwM : (w : EuclideanSpace ℝ (Fin 3)) ∈ interior M := by
    by_contra hn
    exact hman.boundary_eq_other.subset
      ((mem_boundary_iff_mem_frontier hc.isClosed hman w).2 ⟨subset_closure w.2, hn⟩) hwi
  have hwQ : (w : EuclideanSpace ℝ (Fin 3)) ∈ interior (closure K) := by
    obtain ⟨O, hO, hOC⟩ := isOpen_induced_iff.1
      (hA'cl.isOpen_compl.connectedComponentIn (x := z))
    exact interior_maximal (fun y hy => subset_closure
      (hC'K ⟨⟨y, interior_subset hy.2⟩, hOC.subset hy.1, rfl⟩)) (hO.inter isOpen_interior)
      ⟨hOC.superset hwO, hwM⟩
  have hIC : interior (closure K) ⊆ Subtype.val '' connectedComponentIn (⋃₀ 𝒰')ᶜ z := by
    have hpre : IsPreconnected (Subtype.val ⁻¹' interior (closure K) : Set M) :=
      IsInducing.subtypeVal.isPreconnected_image.1 (by
        rw [image_preimage_eq_of_subset (by
          rw [Subtype.range_coe]; exact interior_subset.trans (hQP.trans hPM))]
        exact hIconn)
    intro y hy
    refine ⟨⟨y, hPM (hQP (interior_subset hy))⟩, ?_, rfl⟩
    rw [connectedComponentIn_eq hwO]
    refine hpre.subset_connectedComponentIn hwQ (fun v hv => ?_) hy
    obtain ⟨v', hv', hvv⟩ := hI hv
    exact Subtype.ext hvv ▸ hv'
  calc closure K ⊆ closure (interior (closure K)) := fun y hy => by
        rw [← himg]
        refine image_closure_subset_closure_image continuous_subtype_val ⟨⟨y, hy⟩, ?_, rfl⟩
        rw [← hQint, hQo.dense_manifoldInterior.closure_eq]
        exact mem_univ _
    _ ⊆ _ := closure_mono hIC

/-- **Refinements of different components add up**, and each is seen alone in its component. -/
theorem isTorusFamily_biUnion {X : Type*} [TopologicalSpace X] {𝒰 : Set (Set X)}
    (h𝒰 : IsTorusFamily 𝒰) {𝒞 : Set (Set X)} (h𝒞 : 𝒞.Finite)
    (hcomp : ∀ C ∈ 𝒞, ∃ x, C = connectedComponentIn (⋃₀ 𝒰)ᶜ x) (𝒲 : Set X → Set (Set X))
    (h𝒲 : ∀ C ∈ 𝒞, IsTorusFamily (𝒲 C) ∧ 𝒰 ⊆ 𝒲 C ∧ ∀ T ∈ 𝒲 C \ 𝒰, T ⊆ C) :
    IsTorusFamily (𝒰 ∪ ⋃ C ∈ 𝒞, 𝒲 C) ∧ ∀ C ∈ 𝒞, ∀ z ∈ C, z ∉ ⋃₀ (𝒰 ∪ ⋃ C ∈ 𝒞, 𝒲 C) →
      connectedComponentIn (⋃₀ (𝒰 ∪ ⋃ C ∈ 𝒞, 𝒲 C))ᶜ z = connectedComponentIn (⋃₀ 𝒲 C)ᶜ z := by
  have heq : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, ∀ z ∈ C, z ∈ C' → C = C' := by
    intro C hC C' hC' z hz hz'
    obtain ⟨x, rfl⟩ := hcomp C hC
    obtain ⟨x', rfl⟩ := hcomp C' hC'
    rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']
  set 𝒱 := 𝒰 ∪ ⋃ C ∈ 𝒞, 𝒲 C
  have hmem : ∀ T ∈ 𝒱, T ∈ 𝒰 ∨ ∃ C ∈ 𝒞, T ∈ 𝒲 C \ 𝒰 := by
    rintro T (hT | hT)
    · exact .inl hT
    · obtain ⟨C, hC, hTC⟩ := mem_iUnion₂.1 hT
      exact (em (T ∈ 𝒰)).imp_right fun h => ⟨C, hC, hTC, h⟩
  refine ⟨⟨h𝒰.1.union (h𝒞.biUnion fun C hC => (h𝒲 C hC).1.1), fun T hT T' hT' hne => ?_,
    fun T hT => ?_⟩, fun C hC z hz hzV => ?_⟩
  · rcases hmem T hT with hU | ⟨C, hC, hTC⟩
    · rcases hmem T' hT' with hU' | ⟨C', hC', hTC'⟩
      · exact h𝒰.2.1 hU hU' hne
      · exact (h𝒲 C' hC').1.2.1 ((h𝒲 C' hC').2.1 hU) hTC'.1 hne
    · rcases hmem T' hT' with hU' | ⟨C', hC', hTC'⟩
      · exact (h𝒲 C hC).1.2.1 hTC.1 ((h𝒲 C hC).2.1 hU') hne
      · by_cases hCC : C = C'
        · exact (h𝒲 C' hC').1.2.1 (hCC ▸ hTC.1) hTC'.1 hne
        · exact disjoint_left.2 fun z hz hz' =>
            hCC (heq C hC C' hC' z ((h𝒲 C hC).2.2 T hTC hz) ((h𝒲 C' hC').2.2 T' hTC' hz'))
  · rcases hmem T hT with hU | ⟨C, hC, hTC⟩
    · exact h𝒰.2.2 T hU
    · exact (h𝒲 C hC).1.2.2 T hTC.1
  have hsub : 𝒲 C ⊆ 𝒱 := fun T hT => Or.inr (mem_biUnion hC hT)
  have hzC : z ∈ (⋃₀ 𝒲 C)ᶜ := fun h => hzV (sUnion_mono hsub h)
  refine (connectedComponentIn_mono _ (compl_subset_compl.2 (sUnion_mono hsub))).antisymm
    (isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hzC) fun w hw => ?_)
  rintro ⟨T, hT, hwT⟩
  have hwC : w ∈ C := by
    obtain ⟨x, rfl⟩ := hcomp C hC
    rw [connectedComponentIn_eq hz]
    exact connectedComponentIn_mono _ (compl_subset_compl.2 (sUnion_mono (h𝒲 _ hC).2.1)) hw
  refine connectedComponentIn_subset _ _ hw ⟨T, ?_, hwT⟩
  rcases hmem T hT with hU | ⟨C', hC', hTC'⟩
  · exact (h𝒲 C hC).2.1 hU
  · exact heq C hC C' hC' w hwC ((h𝒲 C' hC').2.2 T hTC' hwT) ▸ hTC'.1

end LowDimensionalTopology.Tower

end
