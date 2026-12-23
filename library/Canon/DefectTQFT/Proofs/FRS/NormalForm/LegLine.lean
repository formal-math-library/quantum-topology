/-
The legs of boundary fields are straight.
-/
import Canon.DefectTQFT.Proofs.FRS.NormalForm.LegLaws
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Leg.LineChart

/-!
# Straight legs

In a settled network the leg of a boundary field runs along the line of its insertion, with
increasing depth, up to a depth below `1`.

## Main results

* `DefectTQFT.FRS.Network.IsSettled.leg_line`: the leg on its line.
-/

open CategoryTheory MonoidalCategory Set Filter Manifold
open RibbonGraphB (level unitSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.Network.IsSettled

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {N : Network X} {W : X.Bulk → Net.Disc X.carrier} {depth : X.carrier → ℝ}
  {proj : X.carrier → X.carrier}

/-- A leg ends to the right of the crossing of its coupon, so below the depth `1`. -/
theorem leg_end_lt (hN : N.IsSettled D depth proj W) {b : X.Bdry} {r : Fin N.graph.ribbons}
    (hb : N.IsBoundaryLeg b r) : depth (N.strand r 1).1 < 1 := by
  obtain ⟨c, hc, hr⟩ := hb
  obtain ⟨x₀, -, hcross, -⟩ := hN.shifted.2.2.1 c (Or.inr ⟨b, hc⟩)
  obtain ⟨bot, top, hl, hbot, -, -⟩ := (hN.boundary c (Or.inl ⟨b, hc⟩)).1
  rw [hc] at hbot
  obtain ⟨m, u, rfl⟩ : ∃ m u, bot = [m, u] :=
    List.length_eq_two.1 (by simpa [CouponKind.bottom] using congrArg List.length hbot)
  obtain ⟨xs, hxs, hxI, hF⟩ := N.legs_attached c false
  rw [hl.1] at hr hF
  obtain rfl : u = r := by simpa using hr
  obtain ⟨a, a', h1, h2, rfl⟩ : ∃ a a', IsAttachedAt (N.strand m) (N.framing m) (N.plaque c)
      true false a ∧ IsAttachedAt (N.strand u) (N.framing u) (N.plaque c) true false a' ∧
      xs = [a, a'] := by
    simp only [List.map_cons, List.map_nil] at hF
    cases hF with
    | cons h1 hF =>
      cases hF with
      | cons h2 hF => cases hF; exact ⟨_, _, h1, h2, rfl⟩
  have hlt : a < a' := by simpa using hxs.pairwise
  have hm : depth (N.strand m 1).1 = 1 :=
    hN.shifted.2.1 m ⟨c, Or.inr ⟨b, hc⟩, by rw [hl.1]; rfl⟩ 1 ⟨zero_le_one, le_rfl⟩
  have e1 : ∀ r x, N.strand r (level true) = (N.plaque c (x, level false), (0 : ℝ)) →
      (N.strand r 1).1 = N.plaque c (x, 0) := fun r x h => by
    simpa [level] using congrArg Prod.fst h
  have hsq : ∀ x ∈ [a, a'], (x, (0 : ℝ)) ∈ unitSquare := fun x hx =>
    ⟨Ioo_subset_Icc_self (hxI x hx), le_rfl, zero_le_one⟩
  rw [e1 m a h1.1] at hm
  rw [e1 u a' h2.1]
  exact (hcross _ (hsq a' (by simp))).2.2 (((hcross _ (hsq a (by simp))).1.1 hm).symm.trans_lt hlt)

/-- **The leg of a boundary field is straight.** -/
theorem leg_line (hN : N.IsSettled D depth proj W) {b : X.Bdry} {r : Fin N.graph.ribbons}
    (hb : N.IsBoundaryLeg b r) : StrictMonoOn (fun s => depth (N.strand r s).1) (Icc 0 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, depth (N.strand r s).1 < 1 ∧ proj (N.strand r s).1 = X.bdryPt b := by
  set f := N.strand r with hfdef
  have hplanar := hb.isPlanar
  have hlt := hN.leg_end_lt hb
  have hfree : N.graph.IsFree (r, false) := (hN.free r false).2 ⟨rfl, Or.inr ⟨b, hb⟩⟩
  obtain ⟨c, hc, hl⟩ := hb
  have hmem := List.mem_of_getElem? hl
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- on a coupon the leg is at its end
  have hend : ∀ c', ∀ s ∈ Icc (0 : ℝ) 1, (f s).1 ∈ N.plaque c' '' unitSquare → c' = c ∧ s = 1 := by
    rintro c' s hs ⟨q, hq, he⟩
    obtain ⟨e, top, hl', hse, -⟩ :=
      exists_level_of_mem_plaque hs (hN.slice r hplanar s hs) hq he.symm
    cases e
    · exact absurd hl' (hfree.2 c' top)
    · exact ⟨(eq_of_mem_legs hl' hmem).1, by simpa [level] using hse⟩
  -- the line
  obtain ⟨cl, γ, Y, Cm, C₀, ε, hL⟩ :=
    exists_isCollarLineChart X.orientation hN.isCollar hN.isCollar.1 (X.bdryPt_boundary b)
  set x : ℝ → X.carrier := fun u => Cm (halfLineMk u, γ 0)
  have hxc : Continuous x :=
    hL.collar.contMDiff.continuous.comp (continuous_halfLineMk.prodMk continuous_const)
  have hxu : ∀ u ∈ Icc (0 : ℝ) 1, depth (x u) = u ∧ proj (x u) = X.bdryPt b := fun u hu => by
    obtain ⟨h1, h2⟩ := hL.collar_eq (halfLineMk u, γ 0)
      (by rw [halfLineCoord_mk_of_nonneg hu.1]; exact hu.2)
    exact ⟨h1.trans (halfLineCoord_mk_of_nonneg hu.1), h2.trans hL.arc_zero⟩
  set A : Set X.carrier := (fun s => (f s).1) '' Icc 0 1
  set P : Set X.carrier := N.plaque c '' unitSquare
  have hA : IsClosed A := (isCompact_Icc.image_of_continuousOn
    (continuous_fst.comp_continuousOn (N.strand_contMDiffOn r).continuousOn)).isClosed
  have hP : IsClosed P := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn
    (N.plaque_contMDiffOn c).continuousOn).isClosed
  have hcover : Icc (0 : ℝ) 1 ⊆ x ⁻¹' A ∪ x ⁻¹' P := fun u hu => by
    obtain ⟨hd, hπ⟩ := hxu u hu
    rcases hN.shifted.2.2.2.1 b (x u) ⟨hd.le.trans hu.2, hπ⟩ with
      ⟨r', ⟨c', hc', hl'⟩, h⟩ | ⟨c', hc', h⟩
    · obtain rfl := (hN.boundaryField b).unique hc' hc
      obtain rfl : r' = r := congrArg Prod.fst (Option.some.inj (hl'.symm.trans hl))
      exact Or.inl h
    · obtain rfl := (hN.boundaryField b).unique hc' hc
      exact Or.inr h
  have hAP : ∀ y ∈ A, y ∈ P → y = (f 1).1 := by
    rintro _ ⟨s, hs, rfl⟩ h
    rw [(hend c s hs h).2]
  have hx0 : x 0 = (f 0).1 := by
    obtain ⟨h1, h2⟩ := hxu 0 h00
    rw [hfdef, (hN.leg b r ⟨c, hc, hl⟩).1, ← h2]
    exact (hN.isCollar.2.2.1 _ ((hN.isCollar.1.eq_zero_iff _).1 h1)).symm
  have h0A : x 0 ∈ A := hx0 ▸ mem_image_of_mem _ h00
  -- the coupon meets the line
  obtain ⟨v, hv, hvP⟩ : ∃ v ∈ Icc (0 : ℝ) 1, x v ∈ P := by
    by_contra hno
    push Not at hno
    obtain ⟨s, hs, hse⟩ := (hcover h11).resolve_right (hno 1 h11)
    have hse' : (f s).1 = x 1 := hse
    have hd : depth (f s).1 = 1 := hse' ▸ (hxu 1 h11).1
    rcases hN.shifted.1 _ hd with
      ⟨r', hr', s', hs', he⟩ | ⟨c', -, h⟩
    · have he' : (N.strand r' s').1 = (f s).1 := he
      obtain ⟨rfl, -⟩ := hN.eq_of_fst_eq (hN.isPlanar_of_depth hs' (by rw [he', hd])) hplanar
        hs' hs he'
      obtain ⟨c', -, hl'⟩ := hr'
      obtain ⟨rfl, -⟩ := eq_of_mem_legs (List.mem_of_getElem? hl') hmem
      exact absurd ((List.getElem?_inj (List.getElem?_eq_some_iff.1 hl').1
        (N.graph.legs_nodup c' false)).1 (hl'.trans hl.symm)) zero_ne_one
    · obtain ⟨rfl, -⟩ := hend c' s hs h
      exact hno 1 h11 (hse' ▸ h)
  -- the end on the line
  obtain ⟨e, he, heA, heP⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _
    (hA.preimage hxc) (hP.preimage hxc) hcover ⟨0, h00, h0A⟩ ⟨v, hv, hvP⟩
  have hxe : x e = (f 1).1 := hAP _ heA heP
  have hde : depth (f 1).1 = e := hxe ▸ (hxu e he).1
  have he1 : e < 1 := hde ▸ hlt
  have he0 : 0 < e := he.1.lt_of_ne fun h => by
    obtain ⟨q, hq, hqe⟩ := heP
    have hb0 := (hN.isCollar.1.eq_zero_iff _).1 (hqe ▸ (hxu e he).1.trans h.symm)
    rw [← (𝓡∂ 2).compl_interior] at hb0
    exact hb0 (N.plaque_interior c q hq)
  have hsub : Icc 0 e ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right he.2
  -- below it there is only the leg
  have hbelow : ∀ u ∈ Icc 0 e, x u ∈ A := fun u hu => by
    rcases eq_or_lt_of_le hu.2 with rfl | hue
    · exact heA
    refine (hcover (hsub hu)).resolve_right fun huP => ?_
    obtain ⟨w, hw, hwA, hwP⟩ := isPreconnected_closed_iff.1 isPreconnected_Icc _ _
      (hA.preimage hxc) (hP.preimage hxc)
      ((Icc_subset_Icc_right hu.2).trans (hsub.trans hcover))
      ⟨0, ⟨le_rfl, hu.1⟩, h0A⟩ ⟨u, ⟨hu.1, le_rfl⟩, huP⟩
    have hw' : w ∈ Icc (0 : ℝ) 1 := hsub ⟨hw.1, hw.2.trans hu.2⟩
    have : w = e := by rw [← (hxu w hw').1, hAP _ hwA hwP, hde]
    linarith [hw.2]
  -- all of the leg is there
  set g : Icc (0 : ℝ) 1 → X.carrier := fun s => (f s).1
  have hg : Topology.IsClosedEmbedding g :=
    (continuous_fst.comp (N.strand_contMDiffOn r).continuousOn.domRestrict).isClosedEmbedding
      fun s t h => Subtype.ext (hN.eq_of_fst_eq hplanar hplanar s.2 t.2 h).2
  have hK : _root_.IsPreconnected (g ⁻¹' (x '' Icc 0 e)) := by
    refine hg.isInducing.isPreconnected_image.1 ?_
    rw [image_preimage_eq_of_subset]
    · exact isPreconnected_Icc.image _ hxc.continuousOn
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨s, hs, hse⟩ := hbelow u hu
      exact ⟨⟨s, hs⟩, hse⟩
  have hall : ∀ s ∈ Icc (0 : ℝ) 1, ∃ u ∈ Icc 0 e, x u = (f s).1 := fun s hs => by
    have h := (hK.image _ continuous_subtype_val.continuousOn).Icc_subset
      (a := (0 : ℝ)) (b := (1 : ℝ)) ⟨⟨0, h00⟩, ⟨0, ⟨le_rfl, he.1⟩, hx0⟩, rfl⟩
      ⟨⟨1, h11⟩, ⟨e, ⟨he.1, le_rfl⟩, hxe⟩, rfl⟩ hs
    obtain ⟨⟨t, ht⟩, hm, rfl⟩ := h
    exact hm
  have hline : ∀ s ∈ Icc (0 : ℝ) 1, depth (f s).1 < 1 ∧ proj (f s).1 = X.bdryPt b := fun s hs => by
    obtain ⟨u, hu, hue⟩ := hall s hs
    obtain ⟨h1, h2⟩ := hxu u (hsub hu)
    exact ⟨hue ▸ h1.trans_lt (hu.2.trans_lt he1), hue ▸ h2⟩
  have hf0 : depth (f 0).1 = 0 := hx0 ▸ (hxu 0 h00).1
  refine ⟨((hN.isCollar.1.contMDiff.continuous.comp continuous_fst).comp_continuousOn
    (N.strand_contMDiffOn r).continuousOn).strictMonoOn_of_injOn_Icc zero_le_one
      (show depth (f 0).1 ≤ depth (f 1).1 by rw [hf0, hde]; exact he.1)
      fun s hs t ht h => ?_, hline⟩
  have h' : depth (f s).1 = depth (f t).1 := h
  refine (hN.eq_of_fst_eq hplanar hplanar hs ht ?_).2
  show (f s).1 = (f t).1
  rw [hL.eq_of_proj hN.isCollar (hline s hs).1.le (hline s hs).2, h',
    ← hL.eq_of_proj hN.isCollar (hline t ht).1.le (hline t ht).2]

end DefectTQFT.FRS.Network.IsSettled

end
