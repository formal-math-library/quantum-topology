/-
Every closed graph in a closed oriented three-manifold is upright in some chart.
-/
import Canon.Bridge.Proofs.Skein.Ribbon.GraphEmbedding
import Canon.Bridge.Proofs.Skein.Ribbon.Upright
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Avoid
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# Drawing closed graphs

In a connected closed three-manifold the flow carries every compact set off the upper graph into
any neighbourhood of the lower one, which embeds in space. A closed graph is moved off the upper
graphs of the components by an isotopy, so it has a neighbourhood that embeds in space, the
components side by side. So it is upright in some chart.

## Main results

* `RibbonSkein.OtherBridge.exists_isUprightIn`: every closed graph is upright in some chart.
-/

noncomputable section

open Set Filter Function TopologicalSpace
open CategoryTheory MonoidalCategory
open scoped Manifold ContDiff Topology
open Canon Canon.GraphSplitting

universe v u

namespace RibbonSkein.OtherBridge

/-- In a connected closed three-manifold a closed set covered by finitely many curves is such that
every compact set off it has a neighbourhood that embeds in space. -/
theorem exists_removable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : ManifoldOrientation (𝓡 3) M) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℝ → M) (K : Set M),
      (∀ i, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k i)) ∧ IsClosed K ∧ K ⊆ ⋃ i, range (k i) ∧
      ∀ C, IsCompact C → Disjoint C K → ∃ (N : Set M) (j : M → EuclideanSpace ℝ (Fin 3)),
        IsOpen N ∧ C ⊆ N ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ j N ∧ InjOn j N ∧
        ∀ x ∈ N, PreservesOrientationAt o (standardOrientation 3) j x := by
  let X : ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace X.carrier := ‹ConnectedSpace M›
  obtain ⟨H₀, hH₀⟩ := exists_linearZeroFlow_hasBranchesToExtrema X
  obtain ⟨H, -, hH, hs, hs'⟩ := exists_isStraight hH₀
  obtain ⟨Γl, hl, -⟩ := exists_graphModel (o := o) hH hs isOpen_univ (subset_univ _)
  obtain ⟨Γh, hh, -⟩ :=
    exists_graphModel (M := X.reverse) o hH.reverse hs' isOpen_univ (subset_univ _)
  obtain ⟨ι, hι, k, hk, -, hcov⟩ := Γh.exists_periodic_cover_spine
  obtain ⟨U, j, hU, hlU, hj, hjinj, hjpos⟩ := exists_spaceMap_spine Γl
  refine ⟨ι, hι, k, H.highGraph, hk, (LinearZeroFlow.isCompact_highGraph hH).isClosed,
    (hh.trans H.lowGraph_reverse) ▸ hcov, fun C hC hd => ?_⟩
  obtain ⟨T, hT⟩ := LinearZeroFlow.exists_time_mapsTo_lowGraph hH hU (hl ▸ hlU) hC hd
  set f : X.carrier → X.carrier := H.flow (-T)
  have hflow : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (H.flow t) := fun t =>
    H.isFlow.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hinv : ∀ t x, H.flow (-t) (H.flow t x) = x := fun t x => H.isFlow.neg_apply _ x
  have hpos : ∀ x, PreservesOrientationAt o o f x := fun x => by
    have h := preservesOrientation_family
      (f := fun z : ℝ × X.carrier => H.flow (z.1 * -T) z.2) (x := x)
      (fun t => ((H.isFlow.contMDiff.comp
        (((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).prodMk
          contMDiff_snd)).of_le (by simp)).contMDiffAt)
      (fun t => bijective_differential_of_leftInverse
        ((hflow (t * -T)).mdifferentiableAt (by simp))
        ((hflow (-(t * -T))).mdifferentiableAt (by simp)) (hinv _))
      (o.orient x) o (by
        have : H.flow 0 = id := funext H.isFlow.map_zero
        simp only [zero_mul, this, id_eq]
        exact isOrientationPreserving_id o x)
    simp only [one_mul] at h
    exact h
  refine ⟨f ⁻¹' U, j ∘ f, hU.preimage (hflow _).continuous, hT T le_rfl,
    hj.comp (hflow _).contMDiffOn fun x hx => hx, fun x hx y hy h => ?_, fun x hx =>
      PreservesOrientationAt.comp (hjpos _ hx) (hpos x)
        ((hj.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))
        ((hflow _).mdifferentiableAt (by simp))⟩
  simpa [f, H.isFlow.apply_neg] using congrArg (H.flow T) (hjinj hx hy h)

/-- Space squeezed into the layer of the given number. -/
def layerMap (i : ℕ) : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  coordMap fun _ x => (i : ℝ) + 1 / 2 + squashTo 0 1 x / 6

theorem contDiff_layerMap (i : ℕ) : ContDiff ℝ ∞ (layerMap i) :=
  contDiff_coordMap fun _ => contDiff_const.add (contDiff_squashTo.div_const 6)

theorem preservesOrientationAt_layerMap (i : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) (layerMap i) x :=
  preservesOrientationAt_coordMap (fun _ => contDiff_const.add (contDiff_squashTo.div_const 6))
    fun l => by
      rw [deriv_const_add, deriv_div_const]
      exact div_pos (deriv_squashTo_pos one_pos _) (by norm_num)

theorem eq_of_layerMap_eq {i i' : ℕ} {x x' : EuclideanSpace ℝ (Fin 3)}
    (h : layerMap i x = layerMap i' x') : i = i' ∧ x = x' := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  simp only [layerMap, coordMap_apply] at h0
  have b := abs_lt.1 (abs_squashTo_lt (a := 0) le_rfl one_pos (x 0))
  have b' := abs_lt.1 (abs_squashTo_lt (a := 0) le_rfl one_pos (x' 0))
  have h1 : (i : ℝ) < i' + 1 := by linarith
  have h2 : (i' : ℝ) < i + 1 := by linarith
  norm_cast at h1 h2
  obtain rfl : i = i' := by omega
  exact ⟨rfl, injective_coordMap (fun _ a b e => squashTo_injective (a := 0) one_pos
    (by simpa using e)) h⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A closed graph in a closed three-manifold has a neighbourhood that embeds in space, keeping
orientations. -/
theorem exists_spaceMap_image {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (o : ManifoldOrientation (𝓡 3) M) (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M) :
    ∃ (N : Set M) (D : M → EuclideanSpace ℝ (Fin 3)), IsOpen N ∧ T.image ⊆ N ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ D N ∧ InjOn D N ∧
      ∀ x ∈ N, PreservesOrientationAt o (standardOrientation 3) D x := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨J, hJ, W, hcover, hdisj, hW⟩ := exists_connected_opens M
  have hex : ∀ i, ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℝ → W i) (K : Set (W i)),
      (∀ a, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k a)) ∧ IsClosed K ∧ K ⊆ ⋃ a, range (k a) ∧
      ∀ C, IsCompact C → Disjoint C K → ∃ (N : Set (W i)) (j : W i → EuclideanSpace ℝ (Fin 3)),
        IsOpen N ∧ C ⊆ N ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ j N ∧ InjOn j N ∧
        ∀ x ∈ N, PreservesOrientationAt (o.restrict (W i)) (standardOrientation 3) j x := fun i =>
    have := (hW i).1
    have := (hW i).2
    exists_removable (o.restrict (W i))
  choose ι hι k K hk hK hKk hrem using hex
  set K' : Set M := ⋃ i, Subtype.val '' K i
  have hK' : IsClosed K' := isClosed_iUnion_of_finite fun i =>
    have := (hW i).1
    ((hK i).isCompact.image continuous_subtype_val).isClosed
  have := Fintype.ofFinite J
  obtain ⟨h, hh, hdisjK⟩ := T.exists_isIsotopicToIdIn_disjoint_image
    (k := fun a : Σ i, ι i => Subtype.val ∘ k a.1 a.2)
    (fun a => contMDiff_subtype_val.comp (hk a.1 a.2)) hK'
    (by
      rintro y hy
      obtain ⟨i, x, hxK, rfl⟩ := mem_iUnion.1 hy
      obtain ⟨a, t, rfl⟩ := mem_iUnion.1 (hKk i hxK)
      exact mem_iUnion.2 ⟨⟨i, a⟩, t, rfl⟩)
    isOpen_univ (subset_univ _)
  have hC : IsCompact (h '' T.image) := T.isCompact_image.image hh.contMDiff.continuous
  have hex' : ∀ i, ∃ (N : Set (W i)) (j : W i → EuclideanSpace ℝ (Fin 3)),
      IsOpen N ∧ Subtype.val ⁻¹' (h '' T.image) ⊆ N ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ j N ∧ InjOn j N ∧
      ∀ x ∈ N, PreservesOrientationAt (o.restrict (W i)) (standardOrientation 3) j x := fun i => by
    have := (hW i).1
    refine hrem i _ (hC.isClosed.preimage continuous_subtype_val).isCompact ?_
    exact disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 hdisjK hx (mem_iUnion.2 ⟨i, x, hx', rfl⟩)
  choose N j hN hCN hj hjinj hjpos using hex'
  choose idx hidx using hcover
  have huniq : ∀ i x, x ∈ W i → idx x = i := fun i x hx => by
    by_contra hne
    exact disjoint_left.1 (hdisj hne) (hidx x) hx
  set num := Fintype.equivFin J
  set D : M → EuclideanSpace ℝ (Fin 3) := fun x => layerMap (num (idx x)) (j (idx x) ⟨x, hidx x⟩)
  set O : Set M := ⋃ i, Subtype.val '' N i
  have hO : IsOpen O := isOpen_iUnion fun i => (W i).2.isOpenMap_subtype_val _ (hN i)
  have hDj : ∀ i (x : W i), D x = layerMap (num i) (j i x) := by
    rintro i ⟨y, hy⟩
    obtain rfl := huniq i y hy
    rfl
  have hat : ∀ y ∈ O, ContMDiffAt (𝓡 3) (𝓡 3) ∞ D y ∧
      PreservesOrientationAt o (standardOrientation 3) D y := by
    intro y hy
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
    have hx' := (hj i).contMDiffAt ((hN i).mem_nhds hx)
    have hDc : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (D ∘ Subtype.val) x :=
      ((contDiff_layerMap (num i)).contMDiff.contMDiffAt.comp x hx').congr_of_eventuallyEq
        (.of_forall fun z => hDj i z)
    have hD : ContMDiffAt (𝓡 3) (𝓡 3) ∞ D (x : M) := contMDiffAt_subtype_iff.1 hDc
    refine ⟨hD, PreservesOrientationAt.of_comp_right (o := o.restrict (W i))
      (ManifoldOrientation.isOrientationPreserving_restrict o (W i) x) ?_
      (hD.mdifferentiableAt
          (by simp)) ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))⟩
    exact ((preservesOrientationAt_layerMap (num i) _).comp (hjpos i x hx)
      ((contDiff_layerMap (num i)).differentiable (by simp) _).mdifferentiableAt
      (hx'.mdifferentiableAt (by simp))).congr (.of_forall fun z => hDj i z)
  have hinj : InjOn D O := by
    intro y hy y' hy' e
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨i', x', hx', rfl⟩ := mem_iUnion.1 hy'
    rw [hDj, hDj] at e
    obtain ⟨hi, hjx⟩ := eq_of_layerMap_eq e
    obtain rfl : i = i' := num.injective (Fin.ext hi)
    rw [hjinj i hx hx' hjx]
  refine ⟨h ⁻¹' O, D ∘ h, hO.preimage hh.contMDiff.continuous, fun x hx => ?_, fun x hx => ?_,
    fun x hx y hy e => hh.bijective.1 (hinj hx hy e), fun x hx => ?_⟩
  · exact mem_iUnion.2 ⟨idx (h x), ⟨h x, hidx _⟩, hCN _ (mem_image_of_mem h hx), rfl⟩
  · exact ((hat _ hx).1.comp x hh.contMDiff.contMDiffAt).contMDiffWithinAt
  · exact PreservesOrientationAt.comp (hat _ hx).2
      (hh.isCompactlyIsotopicToId.isOrientationPreserving (o := o) x)
      ((hat _ hx).1.mdifferentiableAt (by simp)) (hh.contMDiff.mdifferentiableAt (by simp))

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- Every closed graph in a closed oriented three-manifold with a point is upright in some
chart. -/
theorem exists_isUprightIn [Nonempty M] (o : Manifold.Orientation (𝓡 3) M)
    (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M) :
    ∃ φ : SpaceChart o, IsUprightIn φ T := by
  obtain ⟨N, D, hN, hTN, hD, hinj, hpos⟩ := exists_spaceMap_image o.toOther T.1
  exact exists_upright_chart T hN hTN hD hinj hpos

end RibbonSkein.OtherBridge
