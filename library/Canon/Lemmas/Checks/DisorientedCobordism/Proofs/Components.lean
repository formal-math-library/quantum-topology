/-
The components of a smooth disoriented surface.
-/
import Canon.Lemmas.Checks.DisorientedCobordism.Classification
import Canon.Lemmas.Checks.DisorientedCobordism.Proofs.Euler
import Canon.Lemmas.ClarkMorrisonWalker.Components

/-!
# The components of a smooth disoriented surface

The components of a smooth disoriented surface are those of its type, the classes of regions which
are joined by seams.  They have the same Euler characteristics and lie at the same circles of the
ends.

## Main results

* `ClarkMorrisonWalker.SmoothCobordism.HasType.exists_componentEquiv`: the components.
-/

open Set Function Topology Manifold Sum AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace ClarkMorrisonWalker.SmoothCobordism

open OpenClosedTFT

variable {S T : DisorientedSmoothing} {M : SmoothCobordism S T} {Y : DisorientedSurface S T}

/-- In the surface cut open, the two sides of a seam are in the regions that the type prescribes. -/
theorem Cut.exists_sides (C : M.Cut) {s : ConnectedComponents M.seam ≃ Y.Seam}
    {r : M.Region ≃ Y.Region}
    (h : ∀ x : M.seam, ∃ φ, IsDefiningFunction M.disorientation φ x ∧ ∀ᶠ y in 𝓝 (x : M.carrier),
      ∀ h, r (M.region y h) = Y.regionOf (inr (inr (s (.mk x), decide (0 < φ y))))) (z : Y.Seam) :
    ∃ x, ∀ b, ∃ p, C.glue p = x ∧ r (C.regionEquiv (.mk p)) = Y.regionOf (inr (inr (z, b))) := by
  obtain ⟨q, rfl⟩ := (C.seamEquiv.trans s).surjective z
  rcases q with a | l
  · refine ⟨_, fun b => ⟨_, C.glue_intervalEnd_eq a b true 0, ?_⟩⟩
    rw [C.apply_regionEquiv_side h (C.glue_intervalEnd_mem_seam _ _) (C.side_arc a b 0),
      ← C.seamEquiv_inl]
    rfl
  · obtain ⟨w⟩ : Nonempty (OverHalfSpace 1 Circle) := ⟨OverHalfSpace.diffeomorph 1 Circle ∞ 1⟩
    refine ⟨_, fun b => ⟨_, C.glue_circleEnd_eq l b true w, ?_⟩⟩
    rw [C.apply_regionEquiv_side h (C.glue_circleEnd_mem_seam _ _) (C.side_loop l b w),
      ← C.seamEquiv_inr]
    rfl

/-- **The components of a smooth disoriented surface** are those of its type, with the same Euler
characteristics. -/
theorem HasType.exists_componentEquiv (h : M.HasType Y) :
    ∃ e : ConnectedComponents M.carrier ≃ Y.Component,
      (∀ m, e (.mk (M.mark m)) = Y.seamComp (Y.seamOf m)) ∧
      (∀ c z, e (.mk (M.circle c z)) =
        Y.compOf (Y.regionOf (Sum.elim inl (fun c => inr (inl c)) c))) ∧
      ∀ x, Y.componentEuler (e (.mk x)) = eulerCharacteristic (connectedComponent x) := by
  classical
  obtain ⟨C⟩ := M.nonempty_cut
  obtain ⟨s, r, hm, hc, hs, hr⟩ := h
  -- the component of the type at a point
  let F (x : M.carrier) : Y.Component := if h : x ∈ M.seam then Y.seamComp (s (.mk ⟨x, h⟩)) else
    Y.compOf (r (M.region x h))
  have hF (p) : F (C.glue p) = Y.compOf (r (C.regionEquiv (.mk p))) := by
    by_cases hp : C.glue p ∈ M.seam
    · have hb {b : Bool} (hb : ∀ φ, IsDefiningFunction M.disorientation φ (C.glue p) →
          ∀ᶠ z in 𝓝 p, C.glue z ∉ M.seam → (0 < φ (C.glue z) ↔ b = true)) :=
        (congrArg Y.compOf (C.apply_regionEquiv_side hs hp hb)).trans (Y.compOf_side _ b)
      refine (dif_pos hp).trans (Eq.symm ?_)
      rcases (C.glue_mem_seam_iff p).1 hp with ⟨a, b, t, rfl⟩ | ⟨l, b, z, rfl⟩
      · exact hb (C.side_arc a b t)
      · exact hb (C.side_loop l b z)
    · exact (dif_neg hp).trans (by rw [C.regionEquiv_mk p hp])
  let : TopologicalSpace Y.Component := ⊥
  have : DiscreteTopology Y.Component := ⟨rfl⟩
  have hFc : Continuous F :=
    (C.isClosedMap_glue.isQuotientMap C.continuous_glue C.surjective_glue).continuous_iff.2
      (((continuous_of_discreteTopology (f := fun p => Y.compOf (r (C.regionEquiv p)))).comp
        ConnectedComponents.continuous_coe).congr fun p => (hF p).symm)
  -- the component of the surface that contains the regions of a class
  let G : Y.Component → ConnectedComponents M.carrier := Quot.lift
    (fun R => C.continuous_glue.connectedComponentsMap (C.regionEquiv.symm (r.symm R))) (by
      rintro _ _ ⟨z, rfl, rfl⟩
      obtain ⟨x, hx⟩ := C.exists_sides hs z
      obtain ⟨p, hp, hpz⟩ := hx true
      obtain ⟨q, hq, hqz⟩ := hx false
      rw [← hpz, ← hqz]
      simp only [Equiv.symm_apply_apply]
      exact congrArg ConnectedComponents.mk (hp.trans hq.symm))
  have hG (x) : G (F x) = .mk x := by
    obtain ⟨p, rfl⟩ := C.surjective_glue x
    rw [hF]
    show C.continuous_glue.connectedComponentsMap (C.regionEquiv.symm (r.symm _)) = _
    simp only [Equiv.symm_apply_apply]
    rfl
  let e : ConnectedComponents M.carrier ≃ Y.Component :=
    { toFun := hFc.connectedComponentsLift
      invFun := G
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
        exact hG x
      right_inv := fun k => by
        obtain ⟨R, rfl⟩ := Quot.exists_rep k
        obtain ⟨R, rfl⟩ := r.surjective R
        obtain ⟨p, rfl⟩ := C.regionEquiv.surjective R
        obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe p
        have h := hG (C.glue p)
        rw [hF] at h
        exact (congrArg hFc.connectedComponentsLift h).trans (hF p) }
  have hmark (m) : e (.mk (M.mark m)) = Y.seamComp (Y.seamOf m) :=
    (dif_pos (M.mark_mem_seam m)).trans (congrArg Y.seamComp (hm m _))
  refine ⟨e, hmark, fun c z => (dif_neg (M.circle_notMem_seam c z)).trans
    (congrArg Y.compOf (hc c z _)), fun x => ?_⟩
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) M.carrier
  have hW : IsClopen (connectedComponent x) := isClopen_connectedComponent
  have hmem (y) : y ∈ connectedComponent x ↔ e (.mk y) = e (.mk x) := by
    rw [e.apply_eq_iff_eq, ConnectedComponents.coe_eq_coe']
  have hreg (R : M.Region) :
      M.regionSet R ⊆ connectedComponent x ↔ Y.compOf (r R) = e (.mk x) := by
    obtain ⟨⟨y, hy⟩, rfl⟩ := ConnectedComponents.surjective_coe R
    refine Iff.trans ⟨fun h => h ⟨hy, rfl⟩, fun h => M.regionSet_subset hW h hy⟩
      ((hmem y).trans (.of_eq (congrArg (· = _) (dif_neg hy))))
  have harc (a : C.Arc) : C.glue (C.surface.intervalEnd (a, true) 0) ∈ connectedComponent x ↔
      Y.seamComp (Y.seamOf (C.start a)) = e (.mk x) := by
    rw [C.glue_start, hmem, hmark]
  have h1 : ∑ᶠ R : {R // Y.compOf R = e (.mk x)}, Y.euler R =
      ∑ᶠ R : {R // M.regionSet R ⊆ connectedComponent x}, eulerCharacteristic (M.regionSet R) :=
    (finsum_comp_equiv (r.subtypeEquiv hreg)).symm.trans (finsum_congr fun R => (hr R).1)
  have h2 := Nat.card_congr ((C.entryEquiv.symm.subtypeEquiv harc).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter _ fun m => Y.seamComp (Y.seamOf m) = e (.mk x)))
  rw [DisorientedSurface.componentEuler, h1, ← C.eulerCharacteristic_add hW, h2,
    add_sub_cancel_right]

end ClarkMorrisonWalker.SmoothCobordism
