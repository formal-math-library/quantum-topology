/-
One model for all normal networks.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.Drawn
import Canon.Lemmas.DefectTQFT.FRS.Existence.Coordinates

/-!
# One model for all normal networks

For given discs at the insertions there is a collar of the boundary whose shift leaves them
alone, and all normal networks with the same figures in the zones and near the boundary are
drawn along their nets in one model.

## Main results

* `DefectTQFT.FRS.Network.AgreeOn.union`: agreement over a union.
* `DefectTQFT.FRS.exists_collar_around`: collars away from the discs.
* `DefectTQFT.FRS.exists_model_of_normal`: the model.
-/

open CategoryTheory MonoidalCategory Set Filter Manifold
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- Networks which agree over two sets agree over their union. -/
theorem Network.AgreeOn.union {h : X.carrier → ℝ} {N N' : Network X} {S T : Set X.carrier}
    (e : Network.AgreeOn h N N' S) (e' : Network.AgreeOn h N N' T) :
    Network.AgreeOn h N N' (S ∪ T) := by
  refine ⟨?_, ?_⟩
  · show {z | z ∈ N.strandFigure h ∧ (z.1.1 ∈ S ∨ z.1.1 ∈ T)} =
      {z | z ∈ N'.strandFigure h ∧ (z.1.1 ∈ S ∨ z.1.1 ∈ T)}
    simp only [and_or_left, ofPred_or]
    exact congrArg₂ (· ∪ ·) e.1 e'.1
  · show {w | w ∈ N.couponFigure ∧ ∃ q, (w.1 q).1 ∈ S ∨ (w.1 q).1 ∈ T} =
      {w | w ∈ N'.couponFigure ∧ ∃ q, (w.1 q).1 ∈ S ∨ (w.1 q).1 ∈ T}
    simp only [exists_or, and_or_left, ofPred_or]
    exact congrArg₂ (· ∪ ·) e.2 e'.2

omit [RightRigidCategory C] in
/-- There is a collar, deeper than which the discs at the insertions lie and whose shift is the
identity around them. -/
theorem exists_collar_around {W : X.Bulk → Net.Disc X.carrier} (hW : IsInsertionDiscs W) :
    ∃ c : BoundaryCollar X.carrier, ∀ b, ∀ x ∈ (W b).carrier,
      1 < c.depth x ∧ c.push =ᶠ[𝓝 x] id := by
  obtain ⟨c, hc⟩ := BoundaryCollar.exists_avoiding X.orientation
    (isClosed_iUnion_of_finite fun b => (W b).isClosed_carrier) (iUnion_subset hW.interior)
  refine ⟨c, fun b x hx => ?_⟩
  have hx' : x ∉ c.map '' {p | halfLineCoord p.1 ≤ 4} := by
    rintro ⟨p, -, rfl⟩
    exact hc p (mem_iUnion.2 ⟨b, hx⟩)
  refine ⟨lt_of_lt_of_le one_lt_two ?_, ?_⟩
  · by_cases hr : x ∈ range c.map
    · obtain ⟨p, rfl⟩ := hr
      rw [c.depth_map]
      exact BoundaryCollar.two_le_three_add_depthProfile
        (by linarith [not_le.1 fun h4 : halfLineCoord p.1 ≤ 4 =>
          hx' ⟨p, h4, rfl⟩])
    · rw [c.depth_of_notMem_range hr]
      norm_num
  · filter_upwards [(isClosed_image_halfLineCoord_le
      (IsLocalDiffeomorph.contMDiff c.isLocalDiffeomorph).continuous 4).isOpen_compl.mem_nhds hx']
      with y hy
    exact c.push_eq_self fun p hp e => hy ⟨p, hp, e⟩

/-- **One model serves all normal networks** with given discs, collar and figures near the
insertions and the boundary. -/
theorem exists_model_of_normal (D : Double X) {W : X.Bulk → Net.Disc X.carrier}
    (hW : IsInsertionDiscs W) {c : BoundaryCollar X.carrier}
    (hc : ∀ b, ∀ x ∈ (W b).carrier, 1 < c.depth x ∧ c.push =ᶠ[𝓝 x] id) {r : X.Bulk → ℝ}
    (hr : ∀ b, 0 < r b ∧ r b < (W b).radius) (T T' : Network X) :
    ∃ P : Model D, (∀ b, ∀ x ∈ (P.zone b).carrier, P.push =ᶠ[𝓝 x] id) ∧
      (∀ b, ∀ x ∈ (W b).carrier, 1 < P.depth x) ∧
      (∀ b, P.zone b = (W b).shrink (r b) (hr b).1 (hr b).2.le) ∧
      (∀ N : Network X, N.IsInRegion D → Network.AgreeOn D.height N T {x | c.depth x < 1 / 2} →
        Network.AgreeOn D.height N T'
          (⋃ b, ((W b).shrink (r b) (hr b).1 (hr b).2.le).openPart) → P.ref.IsInRegion D) ∧
      ∀ N : Network X, N.IsSettled D c.depth c.proj W → N.HasStraightLegs c.depth c.proj →
        ∀ U, N.IsStarred W U c.depth c.proj → N.HasSingleExit W r →
        Network.AgreeOn D.height N T {x | c.depth x < 1 / 2} →
        Network.AgreeOn D.height N T'
          (⋃ b, ((W b).shrink (r b) (hr b).1 (hr b).2.le).openPart) →
        ∃ (G V E : Set X.carrier) (disc : X.carrier → Net.Disc X.carrier),
          Net.IsNet G ∧ markSet X ⊆ G ∧
          (∀ x ∉ G, Nonempty (connectedComponentIn Gᶜ x ≃ₜ ℝ × ℝ)) ∧
          IsDrawnAlong P G V E disc N ∧ P.IsTidy N ∧ P.HasStraightCuts G disc N := by
  classical
  set S₀ : Set X.carrier := {x | c.depth x < 1 / 2}
  set Z := ⋃ b, ((W b).shrink (r b) (hr b).1 (hr b).2.le).openPart
  let ref : Network X :=
    if h : ∃ N : Network X, N.IsInRegion D ∧ Network.AgreeOn D.height N T S₀ ∧
      Network.AgreeOn D.height N T' Z
    then h.choose else T
  have hpush : ∀ b, ∀ x ∈ (W b).carrier, c.push x = x := fun b x hx =>
    (hc b x hx).2.eq_of_nhds
  let P : Model D :=
    { depth := c.depth, proj := c.proj, isCollar := c.isCollar
      push := c.push, contMDiff_push := c.contMDiff_push, injective_push := c.injective_push
      injective_mfderiv_push := c.injective_mfderiv_push, range_push := c.range_push
      push_boundary := fun x hx => c.push_boundary hx
      zone := fun b => (W b).shrink (r b) (hr b).1 (hr b).2.le
      zone_centre := hW.centre
      zone_interior := fun b => ((W b).carrier_shrink_subset _ _).trans (hW.interior b)
      zone_disjoint := fun b b' hbb => (hW.disjoint b b' hbb).mono
        ((W b).carrier_shrink_subset _ _) ((W b').carrier_shrink_subset _ _)
      push_zone := fun b x hx => hpush b x ((W b).carrier_shrink_subset _ _ hx)
      ref := ref }
  refine ⟨P, fun b x hx => (hc b x ((W b).carrier_shrink_subset (hr b).1 (hr b).2.le hx)).2,
    fun b x hx => (hc b x hx).1, fun _ => rfl, fun N h0 h1 h2 => ?_,
    fun N hN hlegs U hU hexit h1 h2 => ?_⟩
  · have hex : ∃ N : Network X, N.IsInRegion D ∧ Network.AgreeOn D.height N T S₀ ∧
        Network.AgreeOn D.height N T' Z := ⟨N, h0, h1, h2⟩
    show ref.IsInRegion D
    rw [show ref = hex.choose from dif_pos hex]
    exact hex.choose_spec.1
  have hex : ∃ N : Network X, N.IsInRegion D ∧ Network.AgreeOn D.height N T S₀ ∧
      Network.AgreeOn D.height N T' Z := ⟨N, hN.region, h1, h2⟩
  have href : ref = hex.choose := dif_pos hex
  have hnormal : N.IsNormal P W U r :=
    ⟨hN, hW, hU, hlegs, hexit, fun b => rfl, fun b x hx => (hc b x hx).2⟩
  refine hnormal.exists_drawn ?_
  show Network.AgreeOn D.height N ref (S₀ ∪ Z)
  rw [href]
  exact (h1.trans hex.choose_spec.2.1.symm).union (h2.trans hex.choose_spec.2.2.symm)

end DefectTQFT.FRS

end
