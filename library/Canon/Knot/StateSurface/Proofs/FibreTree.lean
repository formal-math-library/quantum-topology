import Canon.Knot.StateSurface.Proofs.BandLoop
import Canon.Knot.StateSurface.Proofs.DehnLabels
import Canon.Knot.StateSurface.Proofs.FibreObstruction
import Canon.Knot.StateSurface.Proofs.FibreWindingSpace
import Canon.Knot.StateSurface.Proofs.Injective.CircleDiscs
import Canon.Knot.StateSurface.Proofs.Injective.Cover
import Canon.Knot.StateSurface.Proofs.Injective.Values
import Canon.Knot.StateSurface.Proofs.LinkedBands
import Canon.Knot.StateSurface.Proofs.SurfaceConnected
import Canon.Lemmas.SkeinStructure.StateSurface.JonesCoefficient

/-!
# A fibred state surface has no cycle in its reduced state graph

On loops at a point of the surface, a winding about the surface has a kernel whose Dehn values
lie in the words in the crossings at one circle, and the loops round the middles of the bands are
in it. Two linked bands forbid this.

## Main results

* `SkeinStructure.StateSurface.Drawing.false_of_winding`
* `SkeinStructure.StateSurface.isTree_reducedStateGraph_of_fibre`
-/

noncomputable section

open Set
open scoped Manifold
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → cls

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  {G : Type} [Group G] {R κ : Fin C.numCrossings × Fin 4 → G}
  {ι : FreeGroup (Fin C.numCrossings) →* G} {φ : ℝ × ℝ → G}
  {Φ : ∀ {a b : L.toPeriodOne.complement}, Quotient a b → G}

/-- With the labels of linked bands, no homomorphism on the loops at a point of the surface has
its kernel among the loops of the surface and kills the loops that miss it. -/
theorem false_of_winding (d : Drawing L F V) (hφ : V.IsFaceLabel R φ) (hΦ : d.IsPathValue R φ Φ)
    (hface : ∀ x, R (C.turn (C.edge x)) = R x) {a b : Fin C.numCrossings × Fin 4}
    (hab : C.side a = C.side b)
    (hne : ∀ w, (R (C.turn a))⁻¹ * R (C.turn b) ≠ κ a * ι w * (κ a)⁻¹)
    (incl : C(↥(F \ L.carrier), L.toPeriodOne.complement)) {x : ↥(F \ L.carrier)}
    (hx : incl x ∈ L.toPeriodOne.upperRegion) (y : Fin C.numCrossings × Fin 4)
    (hsurf : ∀ σ : Quotient x x, ∃ w, Φ (σ.map incl) = R y * κ a * ι w * (R y * κ a)⁻¹)
    (f : FundamentalGroup L.toPeriodOne.complement (incl x) →* Multiplicative ℤ)
    (hker : f.ker ≤ (FundamentalGroup.map incl x).range)
    (hwind : ∀ (z : L.toPeriodOne.complement) (δ : Path (incl x) z) (γ : Path z z),
      (∀ t, (γ t : EuclideanSpace ℝ (Fin 3)) ∉ F) →
        f (FundamentalGroup.fromPath (cls ((δ.trans γ).trans δ.symm))) = 1) : False := by
  let ψ : FundamentalGroup L.toPeriodOne.complement (incl x) →* G :=
    { toFun := fun g => Φ g.toPath
      map_one' := Canon.value_refl_eq_one hΦ.mul _
      map_mul' := fun g h => hΦ.mul h.toPath g.toPath }
  refine false_of_normal_of_linked hface hab hne ψ f.ker (R y) (fun g hg => ?_) (fun c => ?_)
    fun z => ?_
  · obtain ⟨s, rfl⟩ := hker hg
    exact hsurf s.toPath
  · obtain ⟨z, hz, γ, hγ, hval⟩ := d.exists_bandLoop hφ hΦ c
    let hU := L.toPeriodOne.isSimplyConnected_upperRegion.isPathConnected
    let δ := hU.joinedIn _ hx z hz
    refine ⟨_, hwind z δ.somePath γ hγ, ?_⟩
    show Φ (cls ((δ.somePath.trans γ).trans δ.somePath.symm)) = _
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hΦ.mul,
      hΦ.symm, hΦ.upper_eq _ (range_subset_iff.2 δ.somePath_mem), hval, inv_one, one_mul, mul_one]
  · obtain ⟨q, hq⟩ := d.exists_quotientLoop hφ hΦ z y hx
    exact ⟨FundamentalGroup.fromPath q, hq⟩

end SkeinStructure.StateSurface.Drawing

namespace SkeinStructure.StateSurface

open Metric
open Knot (stereoInv)

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {D : Diagram.PlaneDiagram n} {P : Diagram.PD}
  {o : P.Orientation}

/-- **The reduced state graph under a fibred state surface is a tree.** -/
theorem isTree_reducedStateGraph_of_fibre (hP : P.Presents o D)
    (hF : D.IsAllAStateSurface L F) (hc : P.IsConnected) (hA : P.IsAAdequate)
    {E : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hE : L.toSphere.IsExteriorAdaptedTo (stereoInv '' F) E) {p : C(E, Circle)}
    (hp : ∀ z : Circle, ∃ e : Bundle.Trivialization (p ⁻¹' {z}) p, z ∈ e.baseSet) {z : Circle}
    (hS : Knot.AmbientIsotopic (Subtype.val ⁻¹' (stereoInv '' F) : Set E) (p ⁻¹' {z})) :
    (StateGraph.circleGraph P fun _ : Fin P.numCrossings => false).IsTree := by
  refine ⟨StateGraph.connected_reducedStateGraph hc hA, ?_⟩
  by_contra hG
  obtain ⟨a, b, ha, hb, hab, hfar, hlink⟩ := exists_linked_bands P o hA hG
  obtain ⟨G, _, R, κ, ι, hι, hface, hdehn, hκ, hedge, hmer, hne⟩ := exists_dehnLabels_linked
    (P.toLinkDiagram_isPlanar o) ((Diagram.PD.isAAdequate_toLinkDiagram_iff P o).2 hA)
  obtain ⟨V, ⟨d⟩⟩ := nonempty_drawing hP hF
  obtain ⟨φ, hφ⟩ := V.exists_isFaceLabel (hc.toLinkDiagram o) R hface
  obtain ⟨Φ, hΦ⟩ := d.exists_pathValue hφ hdehn
  -- a point of a band beside the circle of `a`
  obtain ⟨s, hs, hκa⟩ : ∃ s : ℝ, (s = 1 / 2 ∨ s = -(1 / 2)) ∧
      κ (a.1, if 0 < s then 1 else 3) = κ a := by
    obtain ⟨c, k⟩ := a
    have h1 : (P.toLinkDiagram o).circleAt (c, 1) = (P.toLinkDiagram o).circleAt (c, 0) :=
      Canon.UnorientedDiagram.circleAt_arcPartner (c, 0)
    have h3 : (P.toLinkDiagram o).circleAt (c, 3) = (P.toLinkDiagram o).circleAt (c, 2) :=
      Canon.UnorientedDiagram.circleAt_arcPartner (c, 2)
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    · exact ⟨1 / 2, Or.inl rfl, by norm_num; exact hκ _ _ h1⟩
    · exact ⟨1 / 2, Or.inl rfl, by norm_num⟩
    · exact ⟨-(1 / 2), Or.inr rfl, by norm_num; exact hκ _ _ h3⟩
    · exact ⟨-(1 / 2), Or.inr rfl, by norm_num⟩
  have hsI : s ∈ Ioo (-1 : ℝ) 1 ∧ s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hu : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  let q := d.bandPoint a.1 (s, 1 / 2)
  have hco : bandBase s (1 / 2) ∈ openSquare ∧ (bandBase s (1 / 2)).1 ≠ 0 ∧
      (bandBase s (1 / 2)).2 ≠ 0 := by
    rcases hs with rfl | rfl <;> norm_num [bandBase]
  have hq : q = d.boxPoint a.1 (bandBase s (1 / 2),
      (1 - 1 / 2) * d.hi a.1 s + 1 / 2 * d.lo a.1 (-s)) := rfl
  have hqL : q ∉ L.carrier := fun h => by
    rcases (d.mem_carrier_iff _ _ (Drawing.openSquare_subset hco.1) _).1 h with ⟨h, -⟩ | ⟨h, -⟩
    exacts [hco.2.2 h, hco.2.1 h]
  have hqF : q ∈ F := d.surface_eq.symm ▸ Or.inr
    (mem_iUnion.2 ⟨a.1, (s, 1 / 2), ⟨Ioo_subset_Icc_self hsI.1, hu⟩, rfl⟩)
  let x : ↥(F \ L.carrier) := ⟨q, hqF, hqL⟩
  obtain ⟨f, hker, hwind⟩ :=
    Fibre.exists_winding_hom_space hE hp hS Drawing.surfaceInclusion (fun _ => rfl) x
  have hxu : q ∈ Drawing.upper (L := L) :=
    hq ▸ Drawing.boxPoint_mem_upper hco.1 hco.2.1 hco.2.2
  obtain ⟨e, he⟩ := d.exists_isEndDisc
  have hfree := exists_comp_eq_of_isConnected hc a.1.pos.ne' V
  have hcirc : ∀ c c' σ σ', e c σ = e c' σ' → _ := fun c c' σ σ' h =>
    d.circleAt_eq_of_isEndDisc he hfree (c := c) (c' := c') (σ := σ) (σ' := σ') h
  have hne' := d.endDisc_ne he hfree ((Diagram.PD.isAAdequate_toLinkDiagram_iff P o).2 hA)
  obtain ⟨𝒞, hsrc, htgt, hmid, hcen, hdisc, hband⟩ := d.exists_graphCover he hne'
  have h𝒞 : d.IsSurfaceCover e 𝒞 :=
    ⟨congrFun hsrc, congrFun htgt, hmid, hcen, fun j w hw => hdisc j _ (mem_range_self w),
      fun c σ s u y hs hu => hband c σ s u y hs (Ioo_subset_Icc_self hu)⟩
  have : PathConnectedSpace ↥(F \ L.carrier) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_diff_carrier hP hc hF).1
  refine d.false_of_winding hφ hΦ hface hab (hne a b ha hb hab hfar hlink)
    Drawing.surfaceInclusion (x := x) hxu (a.1, if 0 < s then 1 else 3) (fun σ => ?_) f hker hwind
  obtain ⟨w, hw⟩ := hΦ.exists_loop_value_of_cover hφ he hdehn hκ hedge hcirc h𝒞
    (Ioo_subset_Icc_self hsI.1) hsI.2 (u := 1 / 2) (by norm_num) (y := x) rfl σ
  exact ⟨w, hw.trans (by rw [hκa])⟩

end SkeinStructure.StateSurface

end
