/-
Connected surfaces with marked points are classified by the genus and the numbers of marked points.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.ElementaryTransport
import Canon.Lemmas.Bordism.MarkedCircles
import Canon.Lemmas.Surface.InteriorType
import Canon.Lemmas.Surface.Puncture

/-!
# Connected bordisms with marked points

Let `W` and `W'` be connected two-dimensional oriented bordisms with empty incoming end, of the
same genus and with equally many boundary circles, and let `P` and `P'` be finite sets of points
of `W` and of `W'` with exactly one point on every boundary circle and with equally many interior
points.  Then an orientation-preserving diffeomorphism from `W` onto `W'` maps `P` onto `P'`.

The outgoing end of `W'` is relabelled along a diffeomorphism of the ends which matches the
marked points of the boundary
(`BordismB.ClosedOrientedManifold.exists_diffeomorph_preserves_image_eq`); the classification of
the connected bordisms (`BordismB.equiv_of_genus_eq`) then gives a diffeomorphism which respects
the collars, hence the marked points of the boundary; and the interior marked points are moved to
their places by a diffeomorphism which fixes the boundary
(`Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected`).

## Main results

* `BordismB.existsUnique_outEnd_mem_of_existsUnique`: a set with one point on every boundary
  circle of a bordism with empty incoming end is a set with one point on every circle of the
  outgoing end.
* `BordismB.ncard_inter_boundary_eq_card`: such a set has as many boundary points as the
  outgoing end has circles.
* `BordismB.isOfType_interior_diff`: the interior of a connected bordism without a finite set
  `P` is a surface of the same genus with one puncture for every boundary circle and one for
  every interior point of `P`.
* `BordismB.exists_diffeomorph_image_eq_of_marked`: the classification with marked points.
-/

open scoped Manifold ContDiff
open Set Function Module

noncomputable section

namespace BordismB

open ClosedOrientedManifold

variable {L L' : ClosedOrientedManifold 1}

/-- The boundary of a two-dimensional bordism with empty incoming end is the image of its
outgoing end. -/
private theorem boundary_eq_range_outEnd' (W : BordismB (ClosedOrientedManifold.empty 1) L) :
    (𝓡∂ 2).boundary W.carrier = range W.outEnd := by
  rw [W.boundary_eq, image_outCollar_zero, image_inCollar_zero, range_eq_empty, empty_union]
  rfl

/-- Let `W` be a bordism with empty incoming end and `P` a set of points of `W` with exactly one
point on every boundary circle.  Then exactly one point of every circle of the outgoing end is
mapped into `P`. -/
theorem existsUnique_outEnd_mem_of_existsUnique (W : BordismB (ClosedOrientedManifold.empty 1) L)
    {P : Set W.carrier}
    (hP : ∀ y ∈ (𝓡∂ 2).boundary W.carrier,
      ∃! x, x ∈ connectedComponentIn ((𝓡∂ 2).boundary W.carrier) y ∧ x ∈ P)
    (c : ConnectedComponents L.carrier) :
    ∃! y, y ∈ W.outEnd ⁻¹' P ∧ ConnectedComponents.mk y = c := by
  obtain ⟨y₀, rfl⟩ := ConnectedComponents.surjective_coe c
  have hemb : Topology.IsEmbedding W.outEnd := W.isClosedEmbedding_outCollar_zero.isEmbedding
  have hcomp : W.outEnd '' connectedComponent y₀ =
      connectedComponentIn ((𝓡∂ 2).boundary W.carrier) (W.outEnd y₀) := by
    have h := image_connectedComponentIn_of_isEmbedding hemb (S₁ := univ)
      (S₂ := (𝓡∂ 2).boundary W.carrier) (by rw [image_univ, W.boundary_eq_range_outEnd']) y₀
    rwa [connectedComponentIn_univ] at h
  obtain ⟨x, ⟨hxc, hxP⟩, hxu⟩ := hP (W.outEnd y₀)
    (W.boundary_eq_range_outEnd' ▸ mem_range_self y₀)
  rw [← hcomp] at hxc
  obtain ⟨y, hy, rfl⟩ := hxc
  refine ⟨y, ⟨hxP, ConnectedComponents.coe_eq_coe'.2 hy⟩, ?_⟩
  rintro y' ⟨hy'P, hy'c⟩
  exact hemb.injective (hxu _ ⟨hcomp ▸ mem_image_of_mem _
    (ConnectedComponents.coe_eq_coe'.1 hy'c), hy'P⟩)

/-- A set with exactly one point on every boundary circle of a bordism with empty incoming end
has as many boundary points as the outgoing end has circles. -/
theorem ncard_inter_boundary_eq_card (W : BordismB (ClosedOrientedManifold.empty 1) L)
    {P : Set W.carrier}
    (hP : ∀ y ∈ (𝓡∂ 2).boundary W.carrier,
      ∃! x, x ∈ connectedComponentIn ((𝓡∂ 2).boundary W.carrier) y ∧ x ∈ P) :
    (P ∩ (𝓡∂ 2).boundary W.carrier).ncard = Fintype.card (ConnectedComponents L.carrier) := by
  have hemb : Topology.IsEmbedding W.outEnd := W.isClosedEmbedding_outCollar_zero.isEmbedding
  have himg : P ∩ (𝓡∂ 2).boundary W.carrier = W.outEnd '' (W.outEnd ⁻¹' P) := by
    rw [image_preimage_eq_inter_range, W.boundary_eq_range_outEnd']
  have hY := W.existsUnique_outEnd_mem_of_existsUnique hP
  have hbij : Bijective fun y : ↥(W.outEnd ⁻¹' P) => ConnectedComponents.mk (y : L.carrier) := by
    refine ⟨fun y₁ y₂ h => ?_, fun c => ?_⟩
    · obtain ⟨z, -, hzu⟩ := hY (ConnectedComponents.mk (y₂ : L.carrier))
      exact Subtype.ext ((hzu y₁ ⟨y₁.2, h⟩).trans (hzu y₂ ⟨y₂.2, rfl⟩).symm)
    · obtain ⟨y, ⟨hy, hyc⟩, -⟩ := hY c
      exact ⟨⟨y, hy⟩, hyc⟩
  rw [himg, ncard_image_of_injective _ hemb.injective, ← Nat.card_coe_set_eq,
    Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card]

/-- **The punctured interior of a connected bordism.**  Let `W` be a connected two-dimensional
bordism with empty incoming end and `P` a finite set of points of `W`.  The interior of `W`
without the points of `P` is a surface without boundary, of the genus of `W`, with one puncture
for every boundary circle of `W` and one for every interior point of `P`. -/
theorem isOfType_interior_diff (W : BordismB (ClosedOrientedManifold.empty 1) L)
    [ConnectedSpace W.carrier] (c : ConnectedComponents W.carrier) {P : Set W.carrier}
    (hfin : P.Finite) :
    Surface.IsOfType ↥((𝓡∂ 2).interior W.carrier \ P) (genus W c) 0
      (Fintype.card (ConnectedComponents L.carrier) +
        (P ∩ (𝓡∂ 2).interior W.carrier).ncard) := by
  classical
  have h0 : Fintype.card (ConnectedComponents (ClosedOrientedManifold.empty 1).carrier) = 0 :=
    card_circles_unit
  have h1 := isOfType_carrier_of_connectedSpace W c
  rw [h0, Nat.zero_add] at h1
  have h2 := h1.interior (𝓡∂ 2) (by simp)
  rw [Nat.add_zero] at h2
  have hVfin : (Subtype.val ⁻¹' P : Set ↥((𝓡∂ 2).interior W.carrier)).Finite :=
    hfin.preimage Subtype.val_injective.injOn
  have h3 := h2.compl_finset hVfin.toFinset
  have hcard : hVfin.toFinset.card = (P ∩ (𝓡∂ 2).interior W.carrier).ncard := by
    rw [← ncard_eq_toFinset_card _ hVfin, ← ncard_image_of_injective _ Subtype.val_injective,
      Subtype.image_preimage_coe, inter_comm]
  rw [hcard] at h3
  refine h3.of_homeomorph
    { toFun := fun x => ⟨x.1.1, x.1.2, fun h => x.2 (hVfin.mem_toFinset.2 h)⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, fun h => z.2.2 (hVfin.mem_toFinset.1 h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun :=
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

/-- **Classification of the connected surfaces with marked points.**  Let `W` and `W'` be
connected two-dimensional oriented bordisms with empty incoming end, of the same genus and with
equally many boundary circles.  Let `P` and `P'` be finite sets of points of `W` and of `W'`
with exactly one point on every boundary circle, and with equally many interior points.  There
is an orientation-preserving diffeomorphism from `W` onto `W'` which maps `P` onto `P'`. -/
theorem exists_diffeomorph_image_eq_of_marked
    (W : BordismB (ClosedOrientedManifold.empty 1) L)
    (W' : BordismB (ClosedOrientedManifold.empty 1) L')
    [ConnectedSpace W.carrier] [ConnectedSpace W'.carrier]
    (hg : ∀ c c', genus W c = genus W' c')
    (hcard : Fintype.card (ConnectedComponents L.carrier) =
      Fintype.card (ConnectedComponents L'.carrier))
    {P : Set W.carrier} {P' : Set W'.carrier} (hfin : P.Finite) (hfin' : P'.Finite)
    (hP : ∀ y ∈ (𝓡∂ 2).boundary W.carrier,
      ∃! x, x ∈ connectedComponentIn ((𝓡∂ 2).boundary W.carrier) y ∧ x ∈ P)
    (hP' : ∀ y ∈ (𝓡∂ 2).boundary W'.carrier,
      ∃! x, x ∈ connectedComponentIn ((𝓡∂ 2).boundary W'.carrier) y ∧ x ∈ P')
    (hn : (P ∩ (𝓡∂ 2).interior W.carrier).ncard = (P' ∩ (𝓡∂ 2).interior W'.carrier).ncard) :
    ∃ Φ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W'.carrier,
      W.orientation.Preserves W'.orientation Φ ∧ Φ '' P = P' := by
  have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- a diffeomorphism of the ends which matches the marked points of the boundary
  obtain ⟨g, hgo, hgY⟩ := exists_diffeomorph_preserves_image_eq L' L hcard.symm
    (W'.existsUnique_outEnd_mem_of_existsUnique hP') (W.existsUnique_outEnd_mem_of_existsUnique hP)
  have : ConnectedSpace (relabelOut W' g hgo).carrier := ‹ConnectedSpace W'.carrier›
  obtain ⟨x'⟩ : Nonempty W'.carrier := inferInstance
  obtain ⟨ψ₀, hψ₀, -, ε, hε, hout⟩ := equiv_of_genus_eq W (relabelOut W' g hgo) fun c c'' =>
    (hg c (ConnectedComponents.mk x')).trans
      (genus_relabelOut W' g hgo c'' (ConnectedComponents.mk x')).symm
  obtain ⟨ψ, hψ, hend⟩ : ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W'.carrier,
      W.orientation.Preserves W'.orientation ψ ∧
      ∀ y : L.carrier, ψ (W.outEnd y) = W'.outEnd (g.symm y) :=
    ⟨ψ₀, hψ₀, fun y => hout (Manifold.halfLineMk 0, y)
      (((halfLine_coord_eq_zero_iff _).2 rfl).trans_lt hε)⟩
  -- the interior of `W'` is a connected open set of interior points
  have hint' : IsOpen ((𝓡∂ 2).interior W'.carrier) := (𝓡∂ 2).isOpen_interior hn0
  have hconn' : IsPreconnected ((𝓡∂ 2).interior W'.carrier) := by
    have h := (isOfType_carrier_of_connectedSpace W' (ConnectedComponents.mk x')).interior
      (𝓡∂ 2) (by simp)
    have := h.connectedSpace
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  -- the interior marked points
  have hAfin : (ψ '' (P ∩ (𝓡∂ 2).interior W.carrier)).Finite := (hfin.inter_of_left _).image _
  have hBfin : (P' ∩ (𝓡∂ 2).interior W'.carrier).Finite := hfin'.inter_of_left _
  have hAint : ψ '' (P ∩ (𝓡∂ 2).interior W.carrier) ⊆ (𝓡∂ 2).interior W'.carrier := by
    rintro _ ⟨x, hx, rfl⟩
    rw [← ψ.image_interior hn0]
    exact mem_image_of_mem _ hx.2
  have := hAfin.to_subtype
  have := hBfin.to_subtype
  obtain ⟨e⟩ : Nonempty (↥(ψ '' (P ∩ (𝓡∂ 2).interior W.carrier)) ≃
      ↥(P' ∩ (𝓡∂ 2).interior W'.carrier)) := by
    refine Finite.card_eq.1 ?_
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact (ncard_image_of_injective (f := ⇑ψ) _ ψ.injective).trans hn
  obtain ⟨θ, hθ, hθW, hθo, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓡∂ 2) (M := W'.carrier) (by simp) hint' hconn' (fun x hx => hx)
    (x := fun a : ↥(ψ '' (P ∩ (𝓡∂ 2).interior W.carrier)) => (a : W'.carrier))
    (y := fun a : ↥(ψ '' (P ∩ (𝓡∂ 2).interior W.carrier)) => ((e a : W'.carrier)))
    Subtype.val_injective (Subtype.val_injective.comp e.injective) (fun a => hAint a.2)
    (fun a => (e a).2.2)
  refine ⟨ψ.trans θ, hψ.diffeomorph_trans (hθo W'.orientation), ?_⟩
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    change θ (ψ x) ∈ P'
    by_cases hxi : x ∈ (𝓡∂ 2).interior W.carrier
    · have ha : ψ x ∈ ψ '' (P ∩ (𝓡∂ 2).interior W.carrier) := ⟨x, ⟨hx, hxi⟩, rfl⟩
      have h1 := hθ ⟨ψ x, ha⟩
      rw [h1]
      exact (e ⟨ψ x, ha⟩).2.1
    · have hxb : x ∈ (𝓡∂ 2).boundary W.carrier := by
        rw [← ModelWithCorners.compl_interior]
        exact hxi
      rw [W.boundary_eq_range_outEnd'] at hxb
      obtain ⟨y, rfl⟩ := hxb
      have hyY : y ∈ W.outEnd ⁻¹' P := hx
      rw [← hgY] at hyY
      obtain ⟨y', hy', rfl⟩ := hyY
      have h2 : W'.outEnd y' ∉ (𝓡∂ 2).interior W'.carrier := by
        have h3 : W'.outEnd y' ∈ (𝓡∂ 2).boundary W'.carrier :=
          W'.boundary_eq_range_outEnd' ▸ mem_range_self y'
        rw [← ModelWithCorners.compl_interior] at h3
        exact h3
      rw [hend, g.symm_apply_apply, hθW _ h2]
      exact hy'
  · intro hz
    by_cases hzi : z ∈ (𝓡∂ 2).interior W'.carrier
    · obtain ⟨x, hx, hxa⟩ := (e.symm ⟨z, hz, hzi⟩).2
      refine ⟨x, hx.1, ?_⟩
      change θ (ψ x) = z
      have h3 := hθ (e.symm ⟨z, hz, hzi⟩)
      rw [e.apply_symm_apply] at h3
      rw [hxa]
      exact h3
    · have hzb : z ∈ (𝓡∂ 2).boundary W'.carrier := by
        rw [← ModelWithCorners.compl_interior]
        exact hzi
      rw [W'.boundary_eq_range_outEnd'] at hzb
      obtain ⟨y', rfl⟩ := hzb
      have hy' : y' ∈ W'.outEnd ⁻¹' P' := hz
      refine ⟨W.outEnd (g y'), ?_, ?_⟩
      · have h4 : g y' ∈ W.outEnd ⁻¹' P := hgY ▸ mem_image_of_mem _ hy'
        exact h4
      · change θ (ψ (W.outEnd (g y'))) = W'.outEnd y'
        rw [hend, g.symm_apply_apply, hθW _ hzi]

end BordismB
