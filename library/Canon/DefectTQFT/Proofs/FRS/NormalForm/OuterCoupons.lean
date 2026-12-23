/-
The outer coupons of settled networks.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.SettledLaws
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Crossing.Depth
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Draw.StrandVelocity

/-!
# The outer coupons of settled networks

An outer coupon is a vertex, an edge or a boundary coupon; a vertex or edge coupon lies beyond the
line of depth `1`, and where the line of depth `1` goes on beyond the square of a boundary coupon
it goes on as a ribbon of a module.

## Main results

* `DefectTQFT.FRS.Network.IsSettled.outer_cases`: the outer coupons.
* `DefectTQFT.FRS.Network.IsSettled.depth_plaque`: vertices and edges are deep.
* `DefectTQFT.FRS.Network.IsSettled.exists_module_through`: the line goes on as module ribbons.
-/

open CategoryTheory MonoidalCategory Set Filter
open RibbonGraphB (level outward unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {N : Network X}
  {D : Double X} {depth : X.carrier → ℝ} {proj : X.carrier → X.carrier}
  {W : X.Bulk → Net.Disc X.carrier}

namespace IsSettled

variable (hN : N.IsSettled D depth proj W)
include hN

/-- An outer coupon is a boundary coupon, a vertex or an edge. -/
theorem outer_cases {c : Fin N.graph.coupons} (hc : N.IsOuterCoupon W c) :
    N.IsLineCoupon c ∨ N.kind c = .vertex ∨ N.kind c = .edge := by
  have hne : (N.plaque c '' unitSquare).Nonempty :=
    ⟨_, mem_image_of_mem _ (show ((0, 0) : ℝ × ℝ) ∈ unitSquare by constructor <;> simp)⟩
  cases hk : N.kind c with
  | vertex => exact Or.inr (Or.inl rfl)
  | edge => exact Or.inr (Or.inr rfl)
  | boundaryVertex y => exact Or.inl (Or.inr ⟨y, hk⟩)
  | boundaryField b => exact Or.inl (Or.inl ⟨b, hk⟩)
  | pair b =>
    obtain ⟨x, hx⟩ := hne
    exact absurd ((W b).openPart_subset_carrier (((hN.fragment b).2.2 c (Or.inl hk)).2 hx))
      (disjoint_left.1 (hc b) hx)
  | bulkField b =>
    obtain ⟨x, hx⟩ := hne
    exact absurd ((W b).openPart_subset_carrier (((hN.fragment b).2.2 c (Or.inr hk)).2 hx))
      (disjoint_left.1 (hc b) hx)

/-- A leg of a boundary field is attached to the coupon of that field alone. -/
theorem eq_of_boundaryLeg {b : X.Bdry} {r : Fin N.graph.ribbons} (hr : N.IsBoundaryLeg b r)
    {c : Fin N.graph.coupons} {top e : Bool} (hl : (r, e) ∈ N.graph.legs c top) :
    e = true ∧ top = false ∧ N.kind c = .boundaryField b := by
  have he : e = true := by
    by_contra hne
    simp only [Bool.not_eq_true] at hne
    subst hne
    exact ((hN.free r false).2 ⟨rfl, Or.inr ⟨b, hr⟩⟩).2 c top hl
  subst he
  obtain ⟨c', hc', hl'⟩ := hr
  obtain ⟨rfl, rfl⟩ := eq_of_mem_legs hl (List.mem_of_getElem? hl')
  exact ⟨rfl, rfl, hc'⟩

/-- The depth along a module ribbon has derivative zero. -/
theorem mfderiv_depth_module {r : Fin N.graph.ribbons} (hr : N.EndsAsModule r) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth (N.strand r s).1
      (curveVelocity (N.strand r) s).1) = 0 := by
  have hu := (uniqueDiffOn_Icc zero_lt_one s hs).uniqueMDiffWithinAt
  have h1 := (hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ))
    (N.strand r s)).comp_hasMFDerivWithinAt s
      ((N.strand_contMDiffOn r s hs).mdifferentiableWithinAt
        (n := ∞) (by simp)).hasMFDerivWithinAt
  have h2 := ((hN.isCollar.1.contMDiff.mdifferentiableAt (x := (N.strand r s).1)
    (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt s h1).mfderivWithin hu
  have h3 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (depth ∘ (Prod.fst ∘ N.strand r))
      (Icc (0 : ℝ) 1) s 0 :=
    (hasMFDerivWithinAt_const (1 : ℝ) _ _).congr_of_eventuallyEq
      (eventually_of_mem self_mem_nhdsWithin fun u hu => hN.shifted.2.1 r hr u hu)
      (hN.shifted.2.1 r hr s hs)
  exact DFunLike.congr_fun (h2.symm.trans (h3.mfderivWithin hu)) (1 : ℝ)

/-- A collar point of a vertex or edge coupon is the start of a module ribbon on its top base. -/
theorem exists_module_attach {c : Fin N.graph.coupons}
    (hc : N.kind c = .vertex ∨ N.kind c = .edge) {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (hd : depth (N.plaque c q) ≤ 1) :
    ∃ r, N.EndsAsModule r ∧ (r, false) ∈ N.graph.legs c true ∧
      (N.strand r 0).1 = N.plaque c q := by
  have hmem : N.plaque c q ∈ collarPart depth N.shadow :=
    ⟨Or.inl (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq⟩), hd⟩
  rcases hN.shifted.2.2.2.2 _ hmem with
    (⟨r, hr, s, hs, he⟩ | ⟨c', hc', q', hq', he⟩) | ⟨b, r, hb, s, hs, he⟩
  · have he' : (N.strand r s).1 = N.plaque c q := he
    have hp := hN.isPlanar_of_depth hs (he'.symm ▸ hd)
    obtain ⟨e, top, hl, rfl, -⟩ := exists_level_of_mem_plaque hs (hN.slice r hp s hs) hq he'
    cases e
    · obtain rfl : top = true := by
        cases top
        · exact absurd (hN.mem_legs hl) (by simp)
        · rfl
      exact ⟨r, hr, hl, he'⟩
    · obtain ⟨c'', hc'', hl''⟩ := hr
      obtain ⟨rfl, -⟩ := eq_of_mem_legs hl (List.mem_of_getElem? hl'')
      rcases hc'' with ⟨y, hy⟩ | ⟨b, hb⟩ <;> rcases hc with h | h <;> simp_all
  · obtain rfl : c' = c := (N.plaque_injective c' c q' hq' q hq he).1
    rcases hc' with ⟨y, hy⟩ | ⟨b, hb⟩ <;> rcases hc with h | h <;> simp_all
  · have he' : (N.strand r s).1 = N.plaque c q := he
    have hp := hN.isPlanar_of_depth hs (he'.symm ▸ hd)
    obtain ⟨e, top, hl, -, -⟩ := exists_level_of_mem_plaque hs (hN.slice r hp s hs) hq he'
    obtain ⟨-, -, hk⟩ := hN.eq_of_boundaryLeg hb hl
    rcases hc with h | h <;> simp_all

/-- **Vertices and edges are deep.**  A collar point of one would be the start of a module ribbon,
where the depth has its minimum on the square, so its differential would vanish. -/
theorem depth_plaque {c : Fin N.graph.coupons} (hc : N.kind c = .vertex ∨ N.kind c = .edge)
    {q : ℝ × ℝ} (hq : q ∈ unitSquare) : 1 < depth (N.plaque c q) := by
  by_contra hle
  have hmin : ∀ q' ∈ unitSquare, 1 ≤ depth (N.plaque c q') := fun q' hq' => by
    by_contra hlt
    obtain ⟨r, hr, -, he⟩ := hN.exists_module_attach hc hq' (not_le.1 hlt).le
    linarith [hN.shifted.2.1 r hr 0 (left_mem_Icc.2 zero_le_one), congrArg depth he]
  obtain ⟨r, hr, hl, he⟩ := hN.exists_module_attach hc hq (not_lt.1 hle)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨xs, -, hxs, hF⟩ := N.legs_attached c true
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hl
  obtain ⟨hlen, hget⟩ := List.forall₂_iff_get.1 hF
  have hat := hget i hi (hlen ▸ hi)
  simp only [List.get_eq_getElem, hie] at hat
  obtain ⟨hpt, ⟨a, β, hβ, hvel⟩, -⟩ := hat
  simp only [level, outward, Bool.false_eq_true, ↓reduceIte, neg_neg, one_smul,
    _root_.mul_one] at hpt hvel
  set x := xs[i]'(hlen ▸ hi)
  have hx : x ∈ Ioo (0 : ℝ) 1 := hxs _ (List.getElem_mem (hlen ▸ hi))
  have hx1 : ((x, 1) : ℝ × ℝ) ∈ unitSquare :=
    ⟨Ioo_subset_Icc_self hx, right_mem_Icc.2 zero_le_one⟩
  have hd1 : depth (N.plaque c (x, 1)) = 1 := by
    exact (congrArg depth (congrArg Prod.fst hpt)).symm.trans (hN.shifted.2.1 r hr 0 h0)
  set p := N.plaque c (x, 1) with hp
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth p
  let Q : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (N.plaque c) unitSquare (x, 1)
  have hF' : HasFDerivWithinAt (depth ∘ N.plaque c) (L.comp Q) unitSquare (x, 1) :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      (((hN.isCollar.1.contMDiff.mdifferentiableAt (x := p)
        (by simp)).hasMFDerivAt).comp_hasMFDerivWithinAt
        (x, 1) (((N.plaque_contMDiffOn c) (x, 1) hx1).mdifferentiableWithinAt
          (by simp)).hasMFDerivWithinAt)
  -- along the base the depth has a minimum
  have hh : HasDerivAt (fun u => (depth ∘ N.plaque c) (u, (1 : ℝ))) (L (Q (1, 0))) x :=
    (hF'.comp_hasDerivWithinAt (f := fun u => ((u, 1) : ℝ × ℝ)) x
      ((hasDerivWithinAt_id x (Icc (0 : ℝ) 1)).prodMk (hasDerivWithinAt_const x _ (1 : ℝ)))
      fun u hu => ⟨hu, right_mem_Icc.2 zero_le_one⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  have hξ : L (Q (1, 0)) = 0 := by
    refine IsLocalMin.hasDerivAt_eq_zero ?_ hh
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with u hu
    show depth (N.plaque c (x, 1)) ≤ depth (N.plaque c (u, 1))
    rw [hd1]
    exact hmin _ ⟨hu, right_mem_Icc.2 zero_le_one⟩
  -- along the ribbon it is constant
  have hv := hN.mfderiv_depth_module hr h0
  have hv' : L (curveVelocity (N.strand r) 0).1 = 0 := by
    rw [show (N.strand r 0).1 = p from congrArg Prod.fst hpt] at hv
    exact hv
  have hη : L (Q (0, 1)) = 0 := by
    have h5 : (curveVelocity (N.strand r) 0).1 = a • Q (1, 0) + β • Q (0, 1) :=
      congrArg Prod.fst hvel
    rw [h5, map_add, map_smul, map_smul, hξ, smul_zero, _root_.zero_add, smul_eq_mul] at hv'
    exact (mul_eq_zero.1 hv').resolve_left hβ.ne'
  refine hN.isCollar.mfderiv_ne_zero (x := p) hd1.le ?_
  obtain ⟨b, hb, -⟩ := N.plaque_positive c (x, 1) hx1
  refine ContinuousLinearMap.ext fun v => DFunLike.congr_fun
    (b.ext (f₁ := (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) depth p).toLinearMap) (f₂ := 0) fun i => ?_) v
  rw [hb]
  generalize Fin.cast finrank_euclideanSpace_fin i = j
  fin_cases j
  · exact hξ
  · exact hη

/-- **The line goes on as module ribbons.**  A point of a coupon which is approached from outside
the coupon along the line of depth `1` lies on a module ribbon. -/
theorem exists_module_through {c : Fin N.graph.coupons} {p : X.carrier}
    (hp : p ∈ N.plaque c '' unitSquare)
    (hcl : p ∈ closure ({x | depth x = 1} \ N.plaque c '' unitSquare)) :
    ∃ r, N.EndsAsModule r ∧ p ∈ (fun s => (N.strand r s).1) '' Icc 0 1 := by
  set S : Set X.carrier :=
    (⋃ r ∈ {r | N.EndsAsModule r}, (fun s => (N.strand r s).1) '' Icc 0 1) ∪
      ⋃ c' ∈ {c' | c' ≠ c}, N.plaque c' '' unitSquare
  have hS : IsClosed S := by
    refine ((toFinite _).isClosed_biUnion fun r _ => ?_).union
      ((toFinite _).isClosed_biUnion fun c' _ => ?_)
    · exact (isCompact_Icc.image_of_continuousOn (N.continuousOn_fst_strand r)).isClosed
    · exact ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
        (N.plaque_contMDiffOn c').continuousOn).isClosed
  have hsub : {x | depth x = 1} \ N.plaque c '' unitSquare ⊆ S := by
    rintro x ⟨hx, hxc⟩
    rcases hN.shifted.1 x hx with ⟨r, hr, hm⟩ | ⟨c', -, hm⟩
    · exact Or.inl (mem_biUnion (show r ∈ {r | N.EndsAsModule r} from hr) hm)
    · exact Or.inr (mem_biUnion (show c' ∈ {c' | c' ≠ c} from fun h => hxc (h ▸ hm)) hm)
  rcases closure_minimal hsub hS hcl with h | h
  · obtain ⟨r, hr, hm⟩ := mem_iUnion₂.1 h
    exact ⟨r, hr, hm⟩
  · obtain ⟨c', hc', q', hq', he⟩ := mem_iUnion₂.1 h
    obtain ⟨q, hq, rfl⟩ := hp
    exact absurd (N.plaque_injective c' c q' hq' q hq he).1 hc'

end IsSettled

end DefectTQFT.FRS.Network

end
