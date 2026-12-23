/-
Straightened stubs of a drawn link over the rim.
-/
import Canon.FoamCategories.Ball.Proofs.RoundMoves.StubPiece
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.FloerLinks.Adapted.Proofs.FittedOutside

/-!
# Stubs over the rim

When a link is drawn and its stubs are straightened over the preimage of a round disc whose rim it
crosses, it is over the rim at the ends of the radial segments only, leaving the disc where the
stub leads forwards and coming to it where the stub leads backwards.

## Main results

* `FloerLinks.RoundMoves.Straightened.exists_stub_of_mem`: points over the disc are on stubs.
* `FloerLinks.RoundMoves.Straightened.deriv_pos_iff`: the direction at the rim.
* `FloerLinks.RoundMoves.Straightened.exists_stub_of_rim`: the link reaches the rim on stubs.
-/

open Set Filter Topology GlFoam FoamCat
open AffineMap (lineMap)
open FloerLinks.MorseFlat FloerLinks.Adapted
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.RoundMoves

/-- A function that is at most zero before a simple zero rises there. -/
theorem deriv_pos_of_nonpos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : DifferentiableAt ℝ f b)
    (hne : deriv f b ≠ 0) (h0 : f b = 0) (hle : ∀ x ∈ Icc a b, f x ≤ 0) : 0 < deriv f b := by
  refine hne.lt_or_gt.resolve_left fun hneg => ?_
  have hev := (hf.hasDerivAt.tendsto_slope.mono_left
    (nhdsWithin_mono (s := Iio b) _ fun x hx => ne_of_lt hx)).eventually_lt_const hneg
  obtain ⟨x, hx, hxI⟩ := (hev.and (Ioo_mem_nhdsLT hab)).exists
  rw [slope_def_field, h0, sub_zero, div_lt_iff_of_neg (sub_neg.2 hxI.2), zero_mul] at hx
  exact hx.not_ge (hle x ⟨hxI.1.le, hxI.2.le⟩)

/-- A function that is at most zero after a simple zero falls there. -/
theorem deriv_neg_of_nonpos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hf : DifferentiableAt ℝ f a)
    (hne : deriv f a ≠ 0) (h0 : f a = 0) (hle : ∀ x ∈ Icc a b, f x ≤ 0) : deriv f a < 0 := by
  refine hne.lt_or_gt.resolve_right fun hpos => ?_
  have hev := (hf.hasDerivAt.tendsto_slope.mono_left
    (nhdsWithin_mono (s := Ioi a) _ fun x hx => ne_of_gt hx)).eventually_const_lt hpos
  obtain ⟨x, hx, hxI⟩ := (hev.and (Ioo_mem_nhdsGT hab)).exists
  rw [slope_def_field, h0, sub_zero, lt_div_iff₀ (sub_pos.2 hxI.1), zero_mul] at hx
  exact hx.not_ge (hle x ⟨hxI.1.le, hxI.2.le⟩)

namespace Straightened

variable {D : DrawnDiagram} {m : ℕ} {U Q V : Set (ℝ × ℝ)} {o : ℝ × ℝ} {ρ : ℝ}
  {k : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hs : Straightened D m U Q V o ρ k)
include hs

/-- A point of a segment outside the disc that lies in `V` is on a stub of the segment. -/
theorem exists_stub_of_mem {e : Fin D.numEdges} (he : ¬InDisc D U e) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (D.tail e) (D.head e)) (hzV : z ∈ V) :
    ∃ x : Stub D U, x.edge = e ∧ z ∈ segment ℝ x.near x.far := by
  obtain ⟨y, hy, hyU⟩ := hs.stub e ⟨z, hz, hzV⟩
  let mk (b : Bool) (hb : (bif b then D.head e else D.tail e) ∉ U) : Stub D U :=
    ⟨(e, b), he, ⟨y, hy, hyU⟩, hb⟩
  have hn : ∀ b hb, (mk b hb).near = y := fun b hb =>
    (Stub.eq_near (x := mk b hb) hs.strictConvex hs.fit hy hyU).symm
  by_cases ht : D.tail e ∈ U
  · have hh : D.head e ∉ U := fun h => he ⟨ht, h⟩
    refine ⟨mk true hh, rfl, ?_⟩
    have hty : y = D.tail e := ((hn true hh).symm.trans (Stub.eq_near (x := mk true hh)
      hs.strictConvex hs.fit (left_mem_segment ℝ _ _) ht).symm)
    show z ∈ segment ℝ (mk true hh).near (D.head e)
    rwa [hn true hh, hty]
  rcases segment_subset_union_of_mem hy hz with h | h
  · refine ⟨mk false ht, rfl, ?_⟩
    show z ∈ segment ℝ (mk false ht).near (D.tail e)
    rwa [hn false ht, segment_symm]
  by_cases hh : D.head e ∈ U
  · refine ⟨mk false ht, rfl, ?_⟩
    have hzU := hs.strictConvex.convex.segment_subset hyU hh h
    rw [Stub.eq_near (x := mk false ht) hs.strictConvex hs.fit hz hzU]
    exact left_mem_segment ℝ _ _
  · refine ⟨mk true hh, rfl, ?_⟩
    show z ∈ segment ℝ (mk true hh).near (D.head e)
    rwa [hn true hh]

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} {c : ℝ × ℝ} {r : ℝ} (hD : Draws D L h)
  (hV : h '' V = roundDisc c r) (hL : CrossesRim L c r)
include hV

theorem chart_image_disc : k.trans h '' roundDisc o ρ = roundDisc c r := by
  rw [show ⇑(k.trans h) = ⇑h ∘ ⇑k from rfl, image_comp, hs.image_disc, hV]

include hL in
theorem rimFun_eq_zero {i : Fin n} {θ : ℝ} {x : Stub D U}
    (hP : planeProj (L i θ) = h (k (hs.rimPoint x))) : rimFun L c r i θ = 0 := by
  show discFun c r (planeProj (L i θ)) = 0
  rw [hP]
  exact discFun_map_eq_zero hL.radius_pos.ne' (hs.chart_image_disc hV) (hs.rimPoint_mem x)
    (hs.rimPoint_notMem_interior x)

include hD

omit hV in
/-- The link is over the end of a radial segment. -/
theorem exists_over_rimPoint (x : Stub D U) :
    ∃ i θ, planeProj (L i θ) = h (k (hs.rimPoint x)) := by
  obtain ⟨-, -, comp, u, hu, -, -, -⟩ := hD
  obtain ⟨φ, -, -, hmaps, hφ⟩ := hs.exists_param (x, true)
  cases hx : x.forwards
  · refine ⟨comp x.edge, u x.edge (φ 0), ?_⟩
    rw [(hu _).2.2 _ (hmaps (left_mem_Icc.2 zero_le_one)), ← hφ 0 (left_mem_Icc.2 zero_le_one)]
    simp [ends, pts, hx]
  · refine ⟨comp x.edge, u x.edge (φ 1), ?_⟩
    rw [(hu _).2.2 _ (hmaps (right_mem_Icc.2 zero_le_one)), ← hφ 1 (right_mem_Icc.2 zero_le_one)]
    simp [ends, pts, hx]

include hL in
/-- The link leaves the disc over the end of a radial segment exactly when its stub leads
forwards. -/
theorem deriv_pos_iff {i : Fin n} {θ : ℝ} {x : Stub D U}
    (hP : planeProj (L i θ) = h (k (hs.rimPoint x))) :
    0 < deriv (rimFun L c r i) θ ↔ x.forwards = true := by
  obtain ⟨-, -, comp, u, hu, -, -, -⟩ := hD
  obtain ⟨φ, hφc, hφm, hmaps, hφ⟩ := hs.exists_param (x, true)
  obtain ⟨huc, hum, hup⟩ := hu x.edge
  have hcv : ContinuousOn (fun t => u x.edge (φ t)) (Icc 0 1) := huc.comp hφc hmaps
  have hlt : u x.edge (φ 0) < u x.edge (φ 1) := hum (hmaps (left_mem_Icc.2 zero_le_one))
    (hmaps (right_mem_Icc.2 zero_le_one))
    (hφm (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one)
  have hle : ∀ v ∈ Icc (u x.edge (φ 0)) (u x.edge (φ 1)),
      rimFun L c r (comp x.edge) v ≤ 0 := fun v hv => by
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc zero_le_one hcv hv
    show discFun c r (planeProj (L (comp x.edge) (u x.edge (φ t)))) ≤ 0
    rw [hup _ (hmaps ht), ← hφ t ht, ← mem_roundDisc_iff_discFun, ← hV]
    exact mem_image_of_mem h (hs.image_segment_subset (x, true) (mem_image_of_mem k
      (segment_eq_image_lineMap ℝ (hs.ends (x, true)).1 (hs.ends (x, true)).2 ▸
        mem_image_of_mem _ ht))).2
  have key : ∀ s ∈ Icc (0 : ℝ) 1,
      lineMap (hs.ends (x, true)).1 (hs.ends (x, true)).2 s = hs.rimPoint x →
      rimFun L c r (comp x.edge) (u x.edge (φ s)) = 0 ∧
      deriv (rimFun L c r i) θ = deriv (rimFun L c r (comp x.edge)) (u x.edge (φ s)) := by
    intro s hs' he
    have hp : planeProj (L (comp x.edge) (u x.edge (φ s))) = h (k (hs.rimPoint x)) := by
      rw [hup _ (hmaps hs'), ← hφ s hs', he]
    refine ⟨hs.rimFun_eq_zero hV hL hp, deriv_rimFun_congr (hL.injective _ _ _ _
      (hP.trans hp.symm) ((mem_frontier_iff_discFun hL.radius_pos.ne').2
        (hs.rimFun_eq_zero hV hL hP)))⟩
  cases hx : x.forwards
  · obtain ⟨h0, he⟩ := key 0 (left_mem_Icc.2 zero_le_one) (by simp [ends, pts, hx])
    have := deriv_neg_of_nonpos hlt (differentiable_rimFun _ _) (hL.deriv_ne h0) h0 hle
    rw [he]
    simpa using this.le
  · obtain ⟨h0, he⟩ := key 1 (right_mem_Icc.2 zero_le_one) (by simp [ends, pts, hx])
    have := deriv_pos_of_nonpos hlt (differentiable_rimFun _ _) (hL.deriv_ne h0) h0 hle
    rw [he]
    simpa using this

omit hV in
/-- Over the rim the link is at the end of a radial segment. -/
theorem exists_stub_of_rim {i : Fin n} {θ : ℝ} {z : ℝ × ℝ} (hz : discFun o ρ z = 0)
    (hP : planeProj (L i θ) = h (k z)) : ∃ x : Stub D U, z = hs.rimPoint x := by
  obtain ⟨-, -, comp, u, hu, -, hcov, -⟩ := id hD
  have hnot : z ∉ interior (roundDisc o ρ) := fun hi =>
    ((mem_interior_iff_discFun hs.radius_pos.ne').1 hi).ne hz
  have hzV : k z ∈ V :=
    hs.image_disc ▸ mem_image_of_mem k (mem_roundDisc_iff_discFun.2 hz.le)
  have hzU : k z ∉ U := fun hU => by
    have hQ := interior_subset (hs.body.subset hU)
    exact hnot (hs.body_subset ((k.injective (hs.fixed hQ)).symm ▸ hQ))
  obtain ⟨e, s, hs', he⟩ := hcov i θ
  have hzs : k z ∈ segment ℝ (D.tail e) (D.head e) := by
    rw [h.injective (hP.symm.trans ((congrArg planeProj he).trans ((hu e).2.2 s hs'))),
      segment_eq_image_lineMap]
    exact mem_image_of_mem _ hs'
  have hout : ¬InDisc D U e := fun hin =>
    hzU (hs.strictConvex.convex.segment_subset hin.1 hin.2 hzs)
  obtain ⟨x, -, hx⟩ := hs.exists_stub_of_mem hout hzs hzV
  obtain ⟨b, y, hy, hyz⟩ := hs.exists_mem_image hx hzV
  obtain rfl := k.injective hyz
  refine ⟨x, ?_⟩
  rw [hs.segment_ends] at hy
  cases b
  · exact absurd (hs.body_subset (hs.inner_subset_body x hy)) hnot
  · exact by_contra fun hne => hnot (hs.mem_interior_of_ne hy hne)

end Straightened

end FloerLinks.RoundMoves

end
