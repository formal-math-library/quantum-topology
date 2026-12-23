/-
Fillings made of the orbits of a flow.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.GilmerMasbaum.LineOrientation
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Filling
import Canon.Lemmas.Manifold.OpensDiffeomorph
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Other.Proofs.Lemmas.Manifold.Disc.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.LevelProjection
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Levels
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SliceMaps

/-!
# Fillings of a flow

An open invariant part of a flow on an oriented four-manifold whose orbits leave a compact part
once, through a slice, is a filling of the slice: its end is the orbit map of the slice.

## Main definitions

* `BordismPresentation.Signature.IsFlowEnd`: such a part.
* `BordismPresentation.Signature.IsFlowEnd.filling`: the filling.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module Canon

noncomputable section

namespace BordismPresentation.Signature

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {o : Manifold.Orientation (𝓡 4) X}
  {V : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X}
  {Y : BordismB.ClosedOrientedManifold 3} {κ : Y.carrier → X}

/-- The orbits through a slice are a local diffeomorphism. -/
theorem isLocalDiffeomorph_orbits (hφ : IsFlowOf φ V)
    (h : IsFlowSlice o.toOther V Y.orientation.toOther κ) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      fun p : ℝ × Y.carrier => φ p.1 (κ p.2) := by
  rintro ⟨t, y⟩
  have h0 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) (0, y) := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_isInteriorPoint
      BoundarylessManifold.isInteriorPoint univ_mem
      (hφ.contMDiff.comp (contMDiff_fst.prodMk (h.contMDiff.comp contMDiff_snd))).contMDiffOn ?_
    set D := differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
      (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) (0, y)
    have hinj : Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
      obtain ⟨a, w⟩ := v
      rw [differential_flowSection hφ (h.contMDiff y)] at hv
      obtain rfl := h.eq_zero_of_differential_eq (r := -a)
        ((neg_smul a (V (κ y))).symm ▸ eq_neg_of_add_eq_zero_right hv)
      rw [map_zero, add_zero, smul_eq_zero] at hv
      rw [hv.resolve_right (h.field_ne_zero y)]
      rfl
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := D.toLinearMap) (by simp)).1 hinj⟩
  let e : (ℝ × Y.carrier) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × Y.carrier) :=
    { toFun := fun z => (z.1 - t, z.2)
      invFun := fun z => (z.1 + t, z.2)
      left_inv := fun z => by simp
      right_inv := fun z => by simp
      contMDiff_toFun := (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
      contMDiff_invFun := (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd }
  have h0' : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) (e (t, y)) := by
    show IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ _ (t - t, y)
    rwa [sub_self]
  refine (((e.isLocalDiffeomorph (t, y)).comp (K := 𝓡 4) (P := X) h0').comp (K := 𝓡 4) (P := X)
    (hφ.isLocalDiffeomorph_time t _)).congr_of_eventuallyEq (.of_forall fun z => ?_)
  show φ z.1 (κ z.2) = φ t (φ (z.1 - t) (κ z.2))
  rw [← hφ.map_add, add_sub_cancel]

/-- With the time last and negated, the orbits through a smooth map preserve orientations at time
zero exactly when a positive frame followed by the reversed field is positive. -/
theorem preservesAt_orbits_swap_iff (hφ : IsFlowOf φ V) (hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ)
    {y : Y.carrier} (hld : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) (0, y))
    {e : Fin 3 → TangentBundle (𝓡 3) Y.carrier} (hey : ∀ i, (e i).proj = y)
    (he : IsPositiveTangentFrame Y.orientation.toOther e) :
    (-(Y.orientation.prod Manifold.lineOrientation)).PreservesAt o
        ((fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) ∘ Prod.swap) (y, (0 : ℝ)) ↔
      IsPositiveTangentFrame o.toOther (sliceTuple V κ e) := by
  rw [Manifold.Orientation.preservesAt_iff_other]
  change PreservesOrientationAt (-(Y.orientation.prod Manifold.lineOrientation)).toOther o.toOther
    _ _ ↔ _
  rw [Manifold.Orientation.toOther_neg, Manifold.Orientation.toOther_prod,
    GilmerMasbaum.toOther_lineOrientation]
  obtain ⟨y', h3, hy', hepos⟩ := he
  obtain rfl : y = y' := (hey 0).symm.trans (hy' 0)
  have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin 4)) =
      finrank ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) := by simp
  have hbij := (hld.mfderivToContinuousLinearEquiv (by simp)).bijective
  set G := (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) ∘ Prod.swap
  have hd : ∀ u : EuclideanSpace ℝ (Fin 3), ∀ r : ℝ,
      differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) G (y, (0 : ℝ)) (u, r) =
        r • V (κ y) + differential (𝓡 3) (𝓡 4) κ y u := fun u r => by
    rw [← differential_flowSection hφ (hκ y)]
    have hs : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
        (Prod.swap : Y.carrier × ℝ → ℝ × Y.carrier) (y, 0) :=
      (contMDiff_snd.prodMk contMDiff_fst).mdifferentiableAt (n := ∞) (by simp)
    exact (DFunLike.congr_fun (mfderiv_comp (g := fun p : ℝ × Y.carrier => φ p.1 (κ p.2))
      (f := Prod.swap) (y, (0 : ℝ)) (hld.mdifferentiableAt (by simp)) hs) (u, r)).trans
      (congrArg (differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
        (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) (0, y))
        (mfderiv_prod_swap (y, (0 : ℝ)) (u, r)))
  set v := prodFrame (fun i => (e (Fin.cast h3 i)).2) fun _ => (-1 : ℝ)
  set A := (differential ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 4) G (y, (0 : ℝ))).toLinearMap
  have hv : IsPositiveFrame
      ((-(Y.orientation.toOther.prod ManifoldOrientation.real)).orient (y, (0 : ℝ))) v := by
    rw [ManifoldOrientation.neg_orient]
    show IsPositiveFrame (-prodOrientation (Y.orientation.toOther.orient y) realOrientation) _
    rw [← prodOrientation_neg_right]
    exact (isPositiveFrame_prodOrientation_iff _ _ _ _).2
      (.inl ⟨hepos, isPositiveFrame_neg_realOrientation (by norm_num)⟩)
  -- the image of that frame is the completed frame
  have himg : frameMap A hfr v = fun i => (sliceTuple V κ e (Fin.cast h4 i)).2 := funext fun i => by
    obtain ⟨σ, hσ⟩ := (prodFrameEquiv (EuclideanSpace ℝ (Fin 3)) ℝ).surjective (Fin.cast hfr i)
    simp only [v, prodFrame, comp_apply, frameMap]
    rw [← hσ, Equiv.symm_apply_apply]
    rcases σ with a | b
    · have hi : Fin.cast h4 i = (Fin.cast h3 a).castSucc := by
        apply Fin.ext
        have := congrArg Fin.val hσ
        simp [prodFrameEquiv] at this ⊢
        omega
      rw [hi, sliceTuple_castSucc, Sum.elim_inl]
      refine (hd _ _).trans ?_
      rw [zero_smul, zero_add]
      show _ = differential (𝓡 3) (𝓡 4) κ (e (Fin.cast h3 a)).proj _
      rw [hey]
    · have hi : Fin.cast h4 i = Fin.last 3 := by
        apply Fin.ext
        have := congrArg Fin.val hσ
        have hb := b.isLt
        simp [prodFrameEquiv] at this hb ⊢
        omega
      rw [hi, sliceTuple_last, Sum.elim_inr]
      refine (hd _ _).trans ?_
      rw [map_zero, add_zero, neg_one_smul, hey]
  have hG : G (y, (0 : ℝ)) = κ y := hφ.map_zero _
  constructor
  · rintro ⟨h', hiff⟩
    refine ⟨κ y, h4, fun k => ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j => ?_) k
      · rw [sliceTuple_last, hey 0]
      · rw [sliceTuple_castSucc]; exact congrArg κ (hey j)
    · exact hG ▸ himg ▸ (hiff v).1 hv
  · rintro ⟨x, _, hx, hpos⟩
    obtain rfl : κ y = x := by rw [← hx (Fin.last 3), sliceTuple_last, hey 0]
    refine preservesOrientation_of_isPositiveFrame ?_ hv hfr (by rw [himg, hG]; exact hpos)
    have : (A : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 4)) =
        (differential (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4)
          (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) (0, y)) ∘ Prod.swap := funext fun v => by
      rw [comp_apply, Prod.swap]
      exact (hd v.1 v.2).trans (differential_flowSection hφ (hκ y) _ _).symm
    exact this ▸ hbij.comp Prod.swap_bijective

/-- The exchange of the time and the point reverses orientations. -/
theorem preservesAt_swap (p : ℝ × Y.carrier) :
    (Manifold.lineOrientation.prod Y.orientation).PreservesAt
      (-(Y.orientation.prod Manifold.lineOrientation)) Prod.swap p :=
  Manifold.Orientation.reverses_prod_swap_of_odd _ _ (by simp; decide) _

/-- The orbits through a slice are positive, the time first. -/
theorem preserves_orbits (hφ : IsFlowOf φ V)
    (h : IsFlowSlice o.toOther V Y.orientation.toOther κ) :
    (Manifold.lineOrientation.prod Y.orientation).Preserves o
      fun p : ℝ × Y.carrier => φ p.1 (κ p.2) := by
  have hld := isLocalDiffeomorph_orbits hφ h
  rintro ⟨t, y⟩
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) (U := range fun s : ℝ => (s, y)) (isPreconnected_range (by fun_prop))
    (fun p _ => hld p) (mem_range_self (0 : ℝ)) ?_ (mem_range_self t)
  obtain ⟨e, hey, he⟩ := exists_isPositiveTangentFrame Y.orientation.toOther y
  have hswap := (preservesAt_orbits_swap_iff hφ h.contMDiff (hld (0, y)) hey he).2 (h.oriented e he)
  have h₁ : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Prod.swap : Y.carrier × ℝ → ℝ × Y.carrier) (y, 0) :=
    (contMDiff_snd.prodMk contMDiff_fst).mdifferentiableAt (n := ∞) (by simp)
  have h₂ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 3).prod 𝓘(ℝ, ℝ))
      (Prod.swap : ℝ × Y.carrier → Y.carrier × ℝ) (0, y) :=
    (contMDiff_snd.prodMk contMDiff_fst).mdifferentiableAt (n := ∞) (by simp)
  exact Manifold.Orientation.PreservesAt.comp
    (g := (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) ∘ Prod.swap) (f := Prod.swap) hswap
    (preservesAt_swap _) (((hld (0, y)).mdifferentiableAt (by simp)).comp (y, (0 : ℝ)) h₁) h₂

/-- A map whose orbits are positive coordinates, the time first, is a slice. -/
theorem isFlowSlice_of_preserves (hφ : IsFlowOf φ V) (hκ : ContMDiff (𝓡 3) (𝓡 4) ∞ κ)
    (hld : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) (0, y))
    (hp : ∀ y, (Manifold.lineOrientation.prod Y.orientation).PreservesAt o
      (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) (0, y)) :
    IsFlowSlice o.toOther V Y.orientation.toOther κ := by
  refine IsFlowSlice.mk_of_exists hκ fun y => ?_
  obtain ⟨e, hey, he⟩ := exists_isPositiveTangentFrame Y.orientation.toOther y
  refine ⟨e, hey, he, (preservesAt_orbits_swap_iff hφ hκ (hld y) hey he).1 ?_⟩
  have h₁ : MDifferentiableAt ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (Prod.swap : Y.carrier × ℝ → ℝ × Y.carrier) (y, 0) :=
    (contMDiff_snd.prodMk contMDiff_fst).mdifferentiableAt (n := ∞) (by simp)
  have h₂ : MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 3)) ((𝓡 3).prod 𝓘(ℝ, ℝ))
      (Prod.swap : ℝ × Y.carrier → Y.carrier × ℝ) (0, y) :=
    (contMDiff_snd.prodMk contMDiff_fst).mdifferentiableAt (n := ∞) (by simp)
  exact Manifold.Orientation.PreservesAt.of_comp_right
    (ψ := (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) ∘ Prod.swap) (j := Prod.swap)
    (preservesAt_swap ((0 : ℝ), y)) (hp y)
    (((hld y).mdifferentiableAt (by simp)).comp (y, (0 : ℝ)) h₁) h₂

/-- The part `A` of the flow `φ` of `V` is open and invariant, and its compact part `K` is left
once by each orbit that leaves it, through the slice `κ`. -/
structure IsFlowEnd (φ : ℝ → X → X) (V : X → EuclideanSpace ℝ (Fin 4))
    (o : Manifold.Orientation (𝓡 4) X) (A K : Set X) {Y : BordismB.ClosedOrientedManifold 3}
    (κ : Y.carrier → X) : Prop where
  isFlow : IsFlowOf φ V
  isOpen : IsOpen A
  flow_mem : ∀ x ∈ A, ∀ t, φ t x ∈ A
  slice : IsFlowSlice o.toOther V Y.orientation.toOther κ
  injective : Injective fun p : ℝ × Y.carrier => φ p.1 (κ p.2)
  isCompact : IsCompact K
  subset : K ⊆ A
  diff_eq : A \ K = (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) '' {p | 0 < p.1}
  isOpen_diff : IsOpen (K \ range κ)

namespace IsFlowEnd

variable {A K : Set X} (h : IsFlowEnd φ V o A K κ)
include h

/-- The slice lies in the part. -/
theorem mem (y : Y.carrier) : κ y ∈ A := by
  have : φ 1 (κ y) ∈ A \ K := h.diff_eq.symm ▸ ⟨(1, y), show (0 : ℝ) < 1 from one_pos, rfl⟩
  simpa [h.isFlow.neg_apply] using h.flow_mem _ this.1 (-1)

/-- The slice lies in the compact part. -/
theorem mem_compact (y : Y.carrier) : κ y ∈ K := by
  by_contra hn
  obtain ⟨⟨t, y'⟩, ht, he⟩ := h.diff_eq.subset ⟨h.mem y, hn⟩
  cases h.injective (a₁ := (t, y')) (a₂ := (0, y)) (he.trans (h.isFlow.map_zero _).symm)
  exact lt_irrefl (0 : ℝ) ht

/-- Every orbit of the part which leaves the compact part meets the slice. -/
theorem mem_range {x : X} (hx : x ∈ A) {t : ℝ} (ht : φ t x ∉ K) :
    x ∈ range fun p : ℝ × Y.carrier => φ p.1 (κ p.2) := by
  obtain ⟨⟨u, y⟩, -, he⟩ := h.diff_eq.subset ⟨h.flow_mem x hx t, ht⟩
  refine ⟨(-t + u, y), ?_⟩
  simp only [h.isFlow.map_add, he, h.isFlow.neg_apply]

/-- The points after a time are the moved complement of the compact part, less the slice. -/
theorem image_ge (a : ℝ) :
    (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) '' {p | a ≤ p.1} =
      A ∩ φ (-a) ⁻¹' (K \ range κ)ᶜ := by
  ext x
  constructor
  · rintro ⟨⟨t, y⟩, ht : a ≤ t, rfl⟩
    refine ⟨h.flow_mem _ (h.mem y) t, ?_⟩
    simp only [mem_preimage, ← h.isFlow.map_add]
    rintro ⟨hk, hn⟩
    rcases ht.lt_or_eq with hlt | rfl
    · exact (h.diff_eq.symm.subset ⟨(-a + t, y), show (0 : ℝ) < -a + t by linarith, rfl⟩).2 hk
    · exact hn ⟨y, by rw [neg_add_cancel, h.isFlow.map_zero]⟩
  · rintro ⟨hx, hn⟩
    have e : φ a (φ (-a) x) = x := by rw [← h.isFlow.map_add, add_neg_cancel, h.isFlow.map_zero]
    by_cases hk : φ (-a) x ∈ K
    · obtain ⟨y, hy⟩ := not_not.1 fun hn' => hn ⟨hk, hn'⟩
      exact ⟨(a, y), le_refl a, (congrArg (φ a) hy).trans e⟩
    · obtain ⟨⟨t, y⟩, ht : 0 < t, he : φ t (κ y) = _⟩ :=
        h.diff_eq.subset ⟨h.flow_mem x hx (-a), hk⟩
      exact ⟨(a + t, y), show a ≤ a + t by linarith,
        show φ (a + t) (κ y) = x by rw [h.isFlow.map_add, he, e]⟩

/-- The points after a time are the moved complement of the compact part. -/
theorem image_gt (a : ℝ) :
    A \ (fun p : ℝ × Y.carrier => φ p.1 (κ p.2)) '' {p | a < p.1} = φ a '' K := by
  ext x
  constructor
  · rintro ⟨hx, hn⟩
    refine ⟨φ (-a) x, by_contra fun hk => ?_, by
      rw [← h.isFlow.map_add, add_neg_cancel, h.isFlow.map_zero]⟩
    obtain ⟨⟨t, y⟩, ht : 0 < t, he : φ t (κ y) = _⟩ :=
      h.diff_eq.subset ⟨h.flow_mem x hx (-a), hk⟩
    exact hn ⟨(a + t, y), show a < a + t by linarith, show φ (a + t) (κ y) = x by
      rw [h.isFlow.map_add, he, ← h.isFlow.map_add, add_neg_cancel, h.isFlow.map_zero]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨h.flow_mem z (h.subset hz) a, ?_⟩
    rintro ⟨⟨t, y⟩, ht : a < t, he : φ t (κ y) = φ a z⟩
    refine (h.diff_eq.symm.subset ⟨(-a + t, y), show (0 : ℝ) < -a + t by linarith, ?_⟩).2 hz
    show φ (-a + t) (κ y) = z
    rw [h.isFlow.map_add, he, h.isFlow.neg_apply]

/-- The end of the filling. -/
def endMap (p : ℝ × Y.carrier) : (⟨A, h.isOpen⟩ : TopologicalSpace.Opens X) :=
  ⟨φ p.1 (κ p.2), h.flow_mem _ (h.mem p.2) p.1⟩

/-- The end is a local diffeomorphism. -/
theorem isLocalDiffeomorph_endMap :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ h.endMap := fun p => by
  have h1 := isLocalDiffeomorph_orbits h.isFlow h.slice p
  exact Manifold.isLocalDiffeomorphAt_of_comp_of_continuousAt
    (Manifold.isLocalDiffeomorph_subtype_val _ (h.endMap p))
    (show IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (Subtype.val ∘ h.endMap) p from h1)
    (Topology.IsInducing.subtypeVal.continuousAt_iff.2 h1.contMDiffAt.continuousAt)

/-- The filling of the slice: the part, with the orbits of the slice as its end. -/
def filling [T2Space X] : Filling Y where
  carrier := (⟨A, h.isOpen⟩ : TopologicalSpace.Opens X)
  orientation := o.restrictOpens ⟨A, h.isOpen⟩
  endMap := h.endMap
  isLocalDiffeomorph_endMap := h.isLocalDiffeomorph_endMap
  injective_endMap _ _ e := h.injective (congrArg Subtype.val e)
  preserves_endMap p :=
    Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      (o.restrictOpens_preserves _ _) (preserves_orbits h.isFlow h.slice p)
      ((Manifold.isLocalDiffeomorph_subtype_val (n := ∞) _ _).mdifferentiableAt (by simp))
      ((h.isLocalDiffeomorph_endMap p).mdifferentiableAt (by simp))
  isClosed_image_ge a := by
    have e : h.endMap '' {p | a ≤ p.1} = Subtype.val ⁻¹' (φ (-a) ⁻¹' (K \ range κ)ᶜ) := by
      refine Subtype.val_injective.image_injective ?_
      rw [← image_comp]
      refine Eq.trans ?_ (Subtype.image_preimage_val _ _).symm
      exact h.image_ge a
    rw [e]
    exact (h.isOpen_diff.isClosed_compl.preimage
      (h.isFlow.contMDiff_time _).continuous).preimage continuous_subtype_val
  isCompact_compl a := by
    rw [Topology.IsInducing.subtypeVal.isCompact_iff, image_compl_eq_range_sdiff_image
      Subtype.val_injective, ← image_comp, Subtype.range_coe_subtype]
    exact (h.image_gt a).symm ▸ h.isCompact.image (h.isFlow.contMDiff_time a).continuous

end IsFlowEnd

end BordismPresentation.Signature

end
