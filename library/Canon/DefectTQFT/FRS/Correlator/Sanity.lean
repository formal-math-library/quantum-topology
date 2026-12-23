/-
Tests of the cobordisms and correlators of world sheets.
-/
import Canon.DefectTQFT.FRS.Correlator
import Canon.DefectTQFT.FRS.Double.Sanity
import Canon.DefectTQFT.FRS.Network.Sanity
import Canon.DefectTQFT.FRS.Witnesses.OneFieldFilling.Filling
import Canon.DefectTQFT.RT.Theory.Sanity
import Canon.Lemmas.DefectTQFT.FRS.EmptySheet
import Canon.Lemmas.DefectTQFT.FRS.ScalarTheory
import Canon.Lemmas.DefectTQFT.FRS.TwoPointFilling.Filling
import Canon.Lemmas.DefectTQFT.RTDefect.LabelDimension
import Canon.Lemmas.DefectTQFT.RTDefect.TensorFrobenius
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereFields
import Canon.Lemmas.FurtherTheory.FRSCorrelator.SphereVector
import Canon.Models.FurtherTheory.FRSCorrelator.SurfaceDouble

/-!
# Tests of the correlators of world sheets

Cobordisms of the construction: the manifold is the connecting manifold of the surface, its outgoing
end is the double, and the Lagrangian subspace consists of the classes that extend to it.  Neither
the double nor the connecting manifold sees the orientation of the sheet.  The fields of all
insertions are found among the coupons, and the ribbons with the colours of an insertion run into
its marked points on the double.  For the empty world sheet every connecting manifold of weight `0`
is one.  The disc with one boundary field, where it is the unit ball with the drawn graph, the disc
with two boundary fields between two modules, the sphere with two bulk fields and the sphere without
insertions have one.  On the bare sphere every network made by the prescription is realised, by one
cobordism up to diffeomorphism.

Correlators: the anomaly of a theory does not enter them.  The empty world sheet has one in every
theory, the unit vector.  The bare sphere has one in every theory, whatever network is taken: the
vector of the shell between the two spheres, times the dimension of the algebra.  Where the scalars
are the morphisms the correlator is the product of the fields, whatever the choices, and isomorphic
modules give the same one.
-/

namespace DefectTQFT.FRS.CorrelatorSanity

open CategoryTheory MonoidalCategory MonObj Set DGGPR
open Manifold.TwistedIBundle (Cover)
open scoped Manifold ContDiff

noncomputable section

universe w v u

section

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {D : Double X}
  {M : DecoratedCobordism DecoratedSurface.empty D.surface}

/-- The connecting manifold with no ribbon graph is no cobordism of the construction, unless
the world sheet has no point. -/
theorem figure_ne_empty (h : IsFRSCobordism D M) [hX : Nonempty X.carrier] :
    ¬ (M.graph.figure.1 = ∅ ∧ M.graph.figure.2 = ∅) := by
  rintro ⟨h₁, h₂⟩
  obtain ⟨-, e, N, -, hN, hs, hc⟩ := h
  rw [h₁, image_empty] at hs
  rw [h₂, image_empty] at hc
  have nc : IsEmpty (Fin N.graph.coupons) := ⟨fun c => by
    have : ((fun q : RibbonGraphB.unitSquare => (N.plaque c (q : ℝ × ℝ), (0 : ℝ))),
        Arrow.mk (N.colouring.coupon c)) ∈ N.couponFigure :=
      ⟨c, rfl, Homeomorph.refl _, fun _ => rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩,
        fun _ _ _ _ h => h⟩
    rwa [← hc] at this⟩
  refine NetworkSanity.not_isFRS_of_isEmpty ⟨fun r => ?_⟩ nc hN
  by_cases hf : N.graph.IsFree (r, true)
  · exact absurd ((hN.1.2.2.2.2.2 r true).1 hf).1 (by simp)
  · simp only [RibbonGraphB.IsFree, N.annular_eq r, true_and, not_forall, not_not] at hf
    obtain ⟨c, -⟩ := hf
    exact isEmptyElim c

/-- For the empty world sheet the construction gives its connecting manifolds of weight `0`. -/
theorem isFRSCobordism_iff_of_isEmpty [IsEmpty X.carrier] :
    IsFRSCobordism D M ↔
      M.weight = 0 ∧ ∃ e, D.IsConnectingManifold M.toBordismB e := by
  refine ⟨fun ⟨hw, e, N, he, _⟩ => ⟨hw, e, he⟩, fun ⟨hw, e, he⟩ => ⟨hw, e, ?_⟩⟩
  have : IsEmpty M.toBordismB.carrier := ⟨fun z => isEmptyElim (e z).1⟩
  let N : Network X :=
    { graph :=
        { ribbons := 0, coupons := 0, dir := isEmptyElim, annular := isEmptyElim
          legs := isEmptyElim
          legs_nodup := fun c => isEmptyElim c
          legs_disjoint := fun c => isEmptyElim c
          annular_not_leg := fun r => isEmptyElim r }
      colouring := ⟨isEmptyElim, fun c => isEmptyElim c⟩
      kind := isEmptyElim, strand := isEmptyElim, framing := isEmptyElim, plaque := isEmptyElim
      dir_eq := fun r => isEmptyElim r
      annular_eq := fun r => isEmptyElim r
      strand_contMDiffOn := fun r => isEmptyElim r
      framing_continuousOn := fun r => isEmptyElim r
      framing_independent := fun r => isEmptyElim r
      plaque_contMDiffOn := fun c => isEmptyElim c
      plaque_interior := fun c => isEmptyElim c
      plaque_positive := fun c => isEmptyElim c
      plaque_injective := fun c => isEmptyElim c
      strand_injective := fun r => isEmptyElim r
      strand_plaque := fun r => isEmptyElim r
      legs_attached := fun c => isEmptyElim c }
  refine ⟨N, he, NetworkSanity.isFRS_of_isEmpty N, ?_, ?_⟩
  · ext z
    exact isEmptyElim z.1.1
  · ext w
    exact isEmptyElim (w.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩).1

/-- The empty world sheet has a cobordism of the construction, the empty one of weight `0`. -/
theorem exists_isFRSCobordism_empty :
    IsFRSCobordism (EmptySheet.double k A) (EmptySheet.filling k A 0) :=
  isFRSCobordism_iff_of_isEmpty.2 ⟨rfl, _, EmptySheet.isConnectingManifold k A⟩

/-- Any two cobordisms of the construction for the empty world sheet are diffeomorphic, with
their graphs and weights: each is the empty filling of weight `0`. -/
theorem isDiffeomorphic_empty
    {M : DecoratedCobordism DecoratedSurface.empty (EmptySheet.double k A).surface}
    (h : IsFRSCobordism (EmptySheet.double k A) M) :
    M.IsDiffeomorphic (EmptySheet.filling k A 0) := by
  obtain ⟨hw, e, -⟩ := h
  have : IsEmpty M.toBordismB.carrier := ⟨fun z => isEmptyElim (e z).1⟩
  have : IsEmpty (EmptySheet.filling k A 0).toBordismB.carrier :=
    inferInstanceAs (IsEmpty (EmptySheet.bordism k A).carrier)
  refine ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
            contMDiff_toFun := fun x => isEmptyElim x
            contMDiff_invFun := fun x => isEmptyElim x }, ?_, ?_, hw⟩
  · exact ⟨Manifold.Orientation.preserves_of_isEmpty _ _ _,
      ⟨1, one_pos, fun p =>
        isEmptyElim (α := (DecoratedSurface.empty (C := C)).surface.carrier) p.2⟩,
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩
  · refine Prod.ext ?_ ?_
    · ext z
      exact isEmptyElim z.1
    · ext w
      exact isEmptyElim (w.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)

/-- A cobordism of the construction is the region between the sheets, bounded by the double. -/
theorem exists_region_bounded_by_double (h : IsFRSCobordism D M) :
    ∃ e : M.toBordismB.carrier → X.carrier × ℝ, Function.Injective e ∧
      range e = {p : X.carrier × ℝ | p.2 ^ 2 ≤ D.height p.1} ∧
      (∀ x, (x, 0) ∈ range e) ∧ (∀ s, e (M.toBordismB.outEnd s) = D.incl s) ∧
      ∀ w, (e w).2 ^ 2 = D.height (e w).1 ↔ w ∈ range M.toBordismB.outEnd := by
  obtain ⟨-, e, N, he, -⟩ := h
  exact ⟨e, he.injective, he.range_eq, DoubleSanity.middle_mem_range D he, he.outEnd,
    DoubleSanity.mem_level_iff D he⟩

/-- **The double and the connecting manifold of the source**, which need no orientation of the
surface: the double is the orientation bundle with the two orientations over each boundary point
identified, and a cobordism of the construction is the quotient of the product of the double and
`[-1, 1]` that identifies `([x, o], t)` with `([x, -o], -t)`. -/
theorem exists_isSurfaceFilling (h : IsFRSCobordism D M) :
    ∃ (p : Cover (𝓡∂ 2) X.carrier → D.surface.surface.carrier)
      (q : D.surface.surface.carrier × Icc (-1 : ℝ) 1 → M.toBordismB.carrier),
      FurtherTheory.FRSCorrelator.IsSurfaceDouble D.surface.surface p ∧
        FurtherTheory.FRSCorrelator.IsSurfaceFilling M.toBordismB p q := by
  obtain ⟨-, e, N, he, -⟩ := h
  obtain ⟨p, q, hp, hq, -⟩ := FurtherTheory.FRSCorrelator.exists_isSurfaceFilling D he
  exact ⟨p, q, hp, hq⟩

/-- The Lagrangian subspace of the double is the one of the classes that extend to a cobordism of
the construction. -/
theorem lagrangian_eq_range_outEnd (h : IsFRSCobordism D M) :
    D.surface.lagrangian = LinearMap.range
      (AlgebraicTopology.singularCohomologyB.map ℝ ℝ 1 M.toBordismB.outEnd) := by
  obtain ⟨-, e, N, he, -⟩ := h
  exact DoubleSanity.lagrangian_eq_range_outEnd D he

/-- In a cobordism of the construction some coupon carries the field of each boundary
insertion. -/
theorem exists_coupon_bdryField (h : IsFRSCobordism D M) (b : X.Bdry) :
    ∃ w ∈ M.graph.figure.2, w.2 = Arrow.mk (X.bdryField b) := by
  obtain ⟨-, e, N, -, hN, -, hc⟩ := h
  obtain ⟨c, hk, -⟩ := hN.1.2.2.2.1 b
  obtain ⟨bot, top, -, -, -, hm⟩ := hN.1.1 c
  rw [hk] at hm
  have : ((fun q : RibbonGraphB.unitSquare => (N.plaque c (q : ℝ × ℝ), (0 : ℝ))),
      Arrow.mk (N.colouring.coupon c)) ∈ N.couponFigure :=
    ⟨c, rfl, Homeomorph.refl _, fun _ => rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ _ _ h => h⟩
  rw [← hc] at this
  obtain ⟨w, hw, he⟩ := this
  exact ⟨w, hw, (congrArg Prod.snd he :).trans hm⟩

/-- In a cobordism of the construction some coupon carries the field of each bulk insertion. -/
theorem exists_coupon_bulkField (h : IsFRSCobordism D M) (b : X.Bulk) :
    ∃ w ∈ M.graph.figure.2,
      w.2 = Arrow.mk ((α_ (X.bulkLeft b) A (X.bulkRight b)).inv ≫ X.bulkField b) := by
  obtain ⟨-, e, N, -, hN, -, hc⟩ := h
  obtain ⟨c, hk, -⟩ := hN.1.2.1 b
  obtain ⟨bot, top, -, -, -, hm⟩ := hN.1.1 c
  rw [hk] at hm
  have : ((fun q : RibbonGraphB.unitSquare => (N.plaque c (q : ℝ × ℝ), (0 : ℝ))),
      Arrow.mk (N.colouring.coupon c)) ∈ N.couponFigure :=
    ⟨c, rfl, Homeomorph.refl _, fun _ => rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩, fun _ _ _ _ h => h⟩
  rw [← hc] at this
  obtain ⟨w, hw, he⟩ := this
  exact ⟨w, hw, (congrArg Prod.snd he :).trans hm⟩

/-- **The marked points of the double are matched to the ribbon graph.**  In a cobordism of the
construction the ribbons of the graph with the colours `U` and `V` of a bulk insertion run into
the two points over it, and those with the colour of a boundary insertion into the point at it. -/
theorem ribbons_reach_marks (h : IsFRSCobordism D M) :
    ∃ e, D.IsConnectingManifold M.toBordismB e ∧
      (∀ (p : X.Bulk) (above : Bool),
        (X.bulkPt p, (if above then 1 else -1) * Real.sqrt (D.height (X.bulkPt p))) ∈
          closure {x | ∃ z ∈ M.graph.figure.1, e z.1 = x ∧
            z.2.2.2 = (if above then X.bulkLeft p else X.bulkRight p)}) ∧
      ∀ b, (X.bdryPt b, (0 : ℝ)) ∈
        closure {x | ∃ z ∈ M.graph.figure.1, e z.1 = x ∧ z.2.2.2 = X.bdryColour b} := by
  obtain ⟨-, e, N, he, hN, hs, -⟩ := h
  have key : ∀ r, (∀ s ∈ Ioo (0 : ℝ) 1, (N.strand r s).2 ^ 2 < D.height (N.strand r s).1) →
      N.strand r 0 ∈
        closure {x | ∃ z ∈ M.graph.figure.1, e z.1 = x ∧ z.2.2.2 = N.colouring.ribbon r} := by
    intro r hr
    have h0 : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact left_mem_Icc.2 zero_le_one
    refine closure_mono ?_ ((((N.strand_contMDiffOn r).continuousOn 0
      (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).mem_closure_image h0)
    rintro _ ⟨s, hsI, rfl⟩
    have hmem : (⟨N.strand r s, (1 : ℝ) • curveVelocity (N.strand r) s,
        (1 : ℝ) • N.framing r s + (0 : ℝ) • curveVelocity (N.strand r) s,
        N.colouring.ribbon r⟩ : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
          TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) ∈ N.strandFigure D.height :=
      ⟨r, s, Ioo_subset_Icc_self hsI, hr s hsI, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [← hs] at hmem
    obtain ⟨z, hz, hzx⟩ := hmem
    exact ⟨z, hz, congrArg Sigma.fst hzx,
      congrArg (fun y : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
        TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C => y.2.2.2) hzx⟩
  refine ⟨e, he, fun p above => ?_, fun b => ?_⟩
  · obtain ⟨c, hc, -⟩ := hN.1.2.1 p
    obtain ⟨bot, top, hlegs, hbot, -⟩ := hN.1.1 c
    obtain ⟨r, hr⟩ : ∃ r, N.IsVertical p above r := by
      simp only [hc, CouponKind.bottom, List.map_eq_cons_iff, List.map_eq_nil_iff] at hbot
      obtain ⟨u, _, rfl, -, a, _, rfl, -, w, _, rfl, -, rfl⟩ := hbot
      exact ⟨if above then u else w, c, hc, by cases above <;> simp [hlegs.1]⟩
    obtain ⟨hcol, hstart⟩ := NetworkSanity.vertical_ribbon hN hr
    obtain ⟨Φ, O, -, hΦ⟩ := hN.2.1.2.2.2
    obtain ⟨-, -, -, -, -, -, -, -, -, hcols⟩ := hΦ p
    obtain ⟨g, -, -, -, -, -, hin, -⟩ := hcols above r hr
    rw [← hcol, ← hstart]
    exact key r fun s hsI => (hin s hsI).2
  · obtain ⟨c, hc, -⟩ := hN.1.2.2.2.1 b
    obtain ⟨bot, top, hlegs, hbot, -⟩ := hN.1.1 c
    obtain ⟨r, hr⟩ : ∃ r, N.IsBoundaryLeg b r := by
      simp only [hc, CouponKind.bottom, List.map_eq_cons_iff, List.map_eq_nil_iff] at hbot
      obtain ⟨m, _, rfl, -, u, _, rfl, -, rfl⟩ := hbot
      exact ⟨u, c, hc, by simp [hlegs.1]⟩
    obtain ⟨hcol, hstart⟩ := NetworkSanity.boundary_ribbon hN hr
    have hplanar : N.IsPlanar r := fun p above ⟨c', hc', hl'⟩ => by
      obtain ⟨c₁, hc₁, hl₁⟩ := hr
      by_cases hcc : c' = c₁
      · rw [hcc, hc₁] at hc'
        cases hc'
      · exact List.disjoint_left.1 (N.graph.legs_disjoint c' false c₁ false (by simp [hcc]))
          (List.mem_of_getElem? hl') (List.mem_of_getElem? hl₁)
    obtain ⟨hflat, hint⟩ := hN.2.1.1 r hplanar
    rw [← hcol, ← hstart]
    refine key r fun s hsI => ?_
    rw [hflat s (Ioo_subset_Icc_self hsI)]
    refine lt_of_eq_of_lt (zero_pow two_ne_zero) ?_
    refine (D.isBoundaryDefining.nonneg _).lt_of_ne fun h0 => ?_
    have hb := (D.isBoundaryDefining.eq_zero_iff _).1 h0.symm
    exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (hint s (Ioo_subset_Ioc_self hsI))) hb

/-- Every coupon of the graph carries the morphism of a fragment of the prescription. -/
theorem coupon_morphism (h : IsFRSCobordism D M) {w : (RibbonGraphB.unitSquare →
    M.toBordismB.carrier) × Arrow C} (hw : w ∈ M.graph.figure.2) :
    ∃ K : CouponKind X, w.2 = K.morphism := by
  obtain ⟨-, e, N, -, hN, -, hc⟩ := h
  obtain ⟨c, hm, -⟩ := hc.subset (mem_image_of_mem _ hw)
  obtain ⟨bot, top, -, -, -, hk⟩ := hN.1.1 c
  exact ⟨N.kind c, hm.trans hk⟩

/-- **Blackboard framing.** Without bulk insertions and with positive germs the ribbons of the
graph run in the middle slice, with framings that point to the side `t > 0`. -/
theorem framing_upward [IsEmpty X.Bulk] (h : IsFRSCobordism D M)
    (hpos : ∀ b, IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)) :
    ∃ e, D.IsConnectingManifold M.toBordismB e ∧ ∀ z ∈ M.graph.figure.1, (e z.1).2 = 0 ∧
      0 < (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.2.1 :
        EuclideanSpace ℝ (Fin 2) × ℝ).2 := by
  obtain ⟨-, e, N, he, hN, hs, -⟩ := h
  refine ⟨e, he, fun z hz => ?_⟩
  obtain ⟨r, s, hsI, hin, a, ha, b, hb, c, hzz⟩ := hs.subset (mem_image_of_mem _ hz)
  have hp : N.IsPlanar r := fun p => isEmptyElim p
  have hpt : e z.1 = N.strand r s := congrArg Sigma.fst hzz
  have hvec : (mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 z.2.2.1 :
      EuclideanSpace ℝ (Fin 2) × ℝ) = b • N.framing r s + c • curveVelocity (N.strand r) s :=
    congrArg (fun y : Σ x : X.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C => (y.2.2.1 : EuclideanSpace ℝ (Fin 2) × ℝ)) hzz
  obtain ⟨hflat, -⟩ := hN.2.1.1 r hp
  refine ⟨hpt ▸ hflat s hsI, ?_⟩
  have hv : (curveVelocity (N.strand r) s).2 = 0 := by
    have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t => (N.strand r t).1) (Icc 0 1) s :=
      (contMDiff_fst.comp_contMDiffOn (N.strand_contMDiffOn r) s hsI).mdifferentiableWithinAt
        (by simp)
    have heq : ∀ t ∈ Icc (0 : ℝ) 1, N.strand r t = ((N.strand r t).1, (0 : ℝ)) := fun t ht =>
      Prod.ext rfl (hflat t ht)
    have hcongr : curveVelocity (N.strand r) s =
        curveVelocity (fun t => ((N.strand r t).1, (0 : ℝ))) s := by
      unfold curveVelocity
      rw [mfderivWithin_congr heq (heq s hsI)]
      rfl
    rw [hcongr, curveVelocity_slice hsI hd]
  have hatt : ∀ e c top, (r, e) ∈ N.graph.legs c top →
      N.framing r (RibbonGraphB.level e) = (0, 1) := fun e c top hm => by
    obtain ⟨xs, -, -, hF⟩ := N.legs_attached c top
    obtain ⟨i, hi, hg⟩ := List.getElem_of_mem hm
    have := hF.get hi (hF.length_eq ▸ hi)
    simp only [List.get_eq_getElem, hg] at this
    exact this.2.2
  have hf : N.framing r s = (0, 1) := by
    rcases eq_or_lt_of_le hsI.1 with h0 | h0
    · subst h0
      by_cases hfree : N.graph.IsFree (r, false)
      · obtain ⟨-, ⟨p, -⟩ | ⟨b, hb'⟩⟩ := (hN.1.2.2.2.2.2 r false).1 hfree
        · exact isEmptyElim p
        · rw [(hN.2.1.2.2.1 b r hb').1,
            (D.isBoundaryDefining.eq_zero_iff _).2 (X.bdryPt_boundary b)] at hin
          exact absurd hin (by norm_num)
      · simp only [RibbonGraphB.IsFree, N.annular_eq r, true_and, not_forall, not_not] at hfree
        obtain ⟨c, top, hm⟩ := hfree
        exact hatt false c top hm
    · rcases eq_or_lt_of_le hsI.2 with h1 | h1
      · subst h1
        obtain ⟨c, hm⟩ := NetworkSanity.ribbon_end_at_coupon hN r
        exact hatt true c false hm
      · exact hN.2.1.2.1 r hp (fun b _ => hpos b) s ⟨h0, h1⟩
  rw [hvec]
  simp [hf, hv, hb]

/-- A cobordism of the construction on a connected world sheet is connected: it is the connecting
manifold, with nothing beside it. -/
theorem preconnectedSpace_of_isFRSCobordism (h : IsFRSCobordism D M)
    [hX : PreconnectedSpace X.carrier] : PreconnectedSpace M.toBordismB.carrier := by
  obtain ⟨-, e, N, he, -⟩ := h
  refine ⟨?_⟩
  rw [((he.contMDiff.continuous.isClosedEmbedding he.injective).isEmbedding.isInducing
    ).isPreconnected_image.symm, image_univ, he.range_eq]
  have hD : Continuous fun x => Real.sqrt (D.height x) :=
    Real.continuous_sqrt.comp D.isBoundaryDefining.contMDiff.continuous
  have : ({p : X.carrier × ℝ | p.2 ^ 2 ≤ D.height p.1}) =
      (fun q : X.carrier × ℝ => (q.1, q.2 * Real.sqrt (D.height q.1))) ''
        (univ ×ˢ Icc (-1 : ℝ) 1) := by
    ext ⟨x, t⟩
    have hx := D.isBoundaryDefining.nonneg x
    have hs := Real.sq_sqrt hx
    constructor
    · intro hp
      have hp' : t ^ 2 ≤ Real.sqrt (D.height x) ^ 2 := hs.symm ▸ hp
      obtain ⟨hl, hr⟩ := abs_le.1 (abs_le_of_sq_le_sq hp' (Real.sqrt_nonneg _))
      rcases (Real.sqrt_nonneg (D.height x)).eq_or_lt with h0 | h0
      · exact ⟨(x, 0), ⟨trivial, by norm_num, by norm_num⟩,
          Prod.ext rfl (by simp only [← h0] at hl hr ⊢; linarith)⟩
      · exact ⟨(x, t / Real.sqrt (D.height x)),
          ⟨trivial, by rw [le_div_iff₀ h0]; linarith, by rw [div_le_one h0]; exact hr⟩,
          Prod.ext rfl (div_mul_cancel₀ t h0.ne')⟩
    · rintro ⟨⟨y, u⟩, ⟨-, hu⟩, he'⟩
      cases he'
      show (u * Real.sqrt (D.height y)) ^ 2 ≤ D.height y
      rw [mul_pow, Real.sq_sqrt (D.isBoundaryDefining.nonneg y)]
      exact mul_le_of_le_one_left (D.isBoundaryDefining.nonneg y)
        ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 ⟨hu.1, hu.2⟩))
  rw [this]
  exact ((isPreconnected_univ.prod isPreconnected_Icc)).image _
    (continuous_fst.prodMk (continuous_snd.mul (hD.comp continuous_fst))).continuousOn

/-- The coupons of a cobordism of the construction are embedded squares of the middle slice,
oriented as the world sheet. -/
theorem coupons_isFRSCobordism (h : IsFRSCobordism D M) :
    ∃ e, D.IsConnectingManifold M.toBordismB e ∧ ∀ w ∈ M.graph.figure.2,
      ∃ g : ℝ × ℝ → X.carrier, RibbonGraphB.IsSameCoupon
          (fun q : RibbonGraphB.unitSquare => (g q, (0 : ℝ))) (e ∘ w.1) ∧
        ∀ q ∈ RibbonGraphB.unitSquare, IsPositivePair X.orientation (g q)
          (squareDeriv g q (1, 0)) (squareDeriv g q (0, 1)) := by
  obtain ⟨-, e, N, he, hN, -, hc⟩ := h
  refine ⟨e, he, fun w hw => ?_⟩
  obtain ⟨c, -, hs⟩ : (e ∘ w.1, w.2) ∈ N.couponFigure := hc ▸ mem_image_of_mem _ hw
  exact ⟨N.plaque c, hs, N.plaque_positive c⟩

/-- Only the diffeomorphism class matters: a cobordism diffeomorphic to one of the construction
is one too. -/
theorem isFRSCobordism_congr {M' : DecoratedCobordism DecoratedSurface.empty D.surface}
    (h : IsFRSCobordism D M) (hM : M.IsDiffeomorphic M') : IsFRSCobordism D M' := by
  obtain ⟨hw, e, N, he, hN, hs, hc⟩ := h
  obtain ⟨ψ, ⟨hψ, -, ⟨ε, hε, hout⟩⟩, hfig, hweight⟩ := hM
  have hd : MDifferentiable (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e :=
    he.contMDiff.mdifferentiable (by simp)
  have hψd : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ := ψ.mdifferentiable (by simp)
  have hψd' : MDifferentiable (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ.symm :=
    ψ.symm.mdifferentiable (by simp)
  refine ⟨hweight ▸ hw, e ∘ ψ.symm, N,
    { contMDiff := he.contMDiff.comp ψ.symm.contMDiff
      injective := he.injective.comp ψ.symm.injective
      preserves := fun x => Manifold.Orientation.PreservesAt.comp (he.preserves (ψ.symm x))
        (hψ.diffeomorph_symm x) (hd _) (hψd' x)
      range_eq := (ψ.symm.surjective.range_comp e).trans he.range_eq
      outEnd := fun s => ?_ }, hN, ?_, ?_⟩
  · have h' := hout (Manifold.halfLineMk 0, s) (by simpa [Manifold.halfLineMk] using hε)
    exact (congrArg e ((ψ.symm_apply_eq).2 h'.symm)).trans (he.outEnd s)
  · rw [← hfig, ← hs]
    simp only [BordismFigure.map, image_image]
    refine image_congr fun z _ => ?_
    have key : ∀ v : TangentSpace (𝓡∂ (2 + 1)) z.1,
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (e ∘ ψ.symm) (ψ z.1)
          (mfderiv (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ψ z.1 v) =
        mfderiv (𝓡∂ (2 + 1)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) e z.1 v := fun v => by
      have h1 := mfderiv_comp_apply z.1 ((hd.comp hψd') _) (hψd z.1) v
      rw [show (e ∘ ψ.symm) ∘ ψ = e from funext fun x => congrArg e (ψ.symm_apply_apply x)] at h1
      exact h1.symm
    exact Sigma.ext (congrArg e (ψ.symm_apply_apply z.1))
      (heq_of_eq (Prod.ext (key _) (Prod.ext (key _) rfl)))
  · rw [← hfig, ← hc]
    simp only [BordismFigure.map, image_image]
    exact image_congr fun w _ =>
      Prod.ext (funext fun q => congrArg e (ψ.symm_apply_apply (w.1 q))) rfl

/-- The disc with one boundary field has a cobordism of the construction: the unit ball, whose
boundary is a double with one marked point, with a coupon in the middle slice. -/
theorem exists_isFRSCobordism_disc (M : Mod C A) (U : C) (ψ : boundaryFields k M M U) :
    ∃ (D : Double (SpiralDisc.sheet M U ψ))
      (N : DecoratedCobordism DecoratedSurface.empty D.surface),
      IsFRSCobordism D N ∧ D.surface.marks.Nonempty ∧ N.graph.figure.1.Nonempty ∧
        N.graph.figure.2.Nonempty := by
  obtain ⟨B⟩ := CGP.UnitBall.nonempty_model
  have h := SpiralFilling.isFRSCobordism_filling M U ψ B
  obtain ⟨w, hw, -⟩ := exists_coupon_bdryField h ()
  obtain ⟨e, -, -, hr⟩ := ribbons_reach_marks h
  obtain ⟨x, z, hz, -⟩ := closure_nonempty_iff.1 ⟨_, hr ()⟩
  exact ⟨_, _, h, singleton_nonempty _, ⟨z, hz⟩, ⟨w, hw⟩⟩

/-- The same ball with another field on its coupon is no cobordism of the construction. -/
theorem isFRSCobordism_disc_iff (M : Mod C A) (U : C) (ψ φ : boundaryFields k M M U)
    (B : CGP.UnitBall.Model) :
    IsFRSCobordism (SpiralFilling.double M U ψ) (SpiralFilling.filling M U φ B) ↔ φ = ψ := by
  refine ⟨fun h => ?_, fun h => h ▸ SpiralFilling.isFRSCobordism_filling M U φ B⟩
  obtain ⟨w, hw, he⟩ := exists_coupon_bdryField h ()
  have hne : (SpiralFilling.graphInBall B M.X U φ.1).nhd.Nonempty :=
    ⟨_, SpiralFilling.draw_mem_chartNhd (v := 0) (by simp)⟩
  have hw' := (congrArg Prod.snd (iSup_pos hne) :
    (SpiralFilling.graphInBall B M.X U φ.1).figure.2 = _) ▸ hw
  obtain ⟨w₀, ⟨c, rfl⟩, hc, -⟩ := hw'
  have : Arrow.mk φ.1 = Arrow.mk ψ.1 := hc.symm.trans he
  exact Subtype.ext ((Arrow.mk_inj _ _).1 this)

/-- **Two boundary fields**: the disc with fields between two modules has a cobordism of the
construction on its turned double, and both fields are on coupons of its graph. -/
theorem exists_isFRSCobordism_pair {M N : Mod C A} {U U' : C} (ψ : boundaryFields k M N U)
    (ψ' : boundaryFields k N M U') :
    ∃ W, IsFRSCobordism (TwoPointDisc.flatTurned ψ ψ') W ∧
      (∃ w ∈ W.graph.figure.2, w.2 = Arrow.mk ψ.1) ∧
        ∃ w ∈ W.graph.figure.2, w.2 = Arrow.mk ψ'.1 := by
  obtain ⟨W, hW⟩ := TwoPointDisc.exists_isFRSCobordism_flat ψ ψ'
  exact ⟨W, hW, exists_coupon_bdryField hW true, exists_coupon_bdryField hW false⟩

/-- **Inner trivalent vertices**: for the sphere without insertions every cobordism of the
construction has coupons with the vertex morphism, from which three `A`-ribbons start, and with
the edge morphism, where two end. -/
theorem vertices_isFRSCobordism_sphere
    {M : DecoratedCobordism DecoratedSurface.empty (BareSphere.double k A).surface}
    (h : IsFRSCobordism (BareSphere.double k A) M) :
    (∃ w ∈ M.graph.figure.2, w.2 = Arrow.mk (vertexMorphism A)) ∧
      ∃ w ∈ M.graph.figure.2, w.2 = Arrow.mk (edgeMorphism A) := by
  obtain ⟨-, e, N, -, hN, -, hc⟩ := h
  have : IsEmpty (BareSphere.sheet k A).Bulk := inferInstanceAs (IsEmpty Empty)
  have : IsEmpty (BareSphere.sheet k A).Bdry := inferInstanceAs (IsEmpty Empty)
  have : Nonempty (BareSphere.sheet k A).carrier :=
    ⟨RoundSheets.toSheet (RoundSheets.polePt true)⟩
  have hX : (𝓡∂ 2).boundary (BareSphere.sheet k A).carrier = ∅ :=
    eq_empty_of_forall_notMem RoundSheets.notMem_boundary_sheet
  have coupon : ∀ c, ∃ w ∈ M.graph.figure.2, w.2 = (N.kind c).morphism := fun c => by
    obtain ⟨bot, top, -, -, -, hm⟩ := hN.1.1 c
    obtain ⟨w, hw, he⟩ := hc.superset (⟨c, rfl, RibbonGraphB.IsSameCoupon.refl _⟩ :
      ((fun q : RibbonGraphB.unitSquare => (N.plaque c (q : ℝ × ℝ), (0 : ℝ))),
        Arrow.mk (N.colouring.coupon c)) ∈ N.couponFigure)
    exact ⟨w, hw, (congrArg Prod.snd he :).trans hm⟩
  have kinds : ∀ c, N.kind c = .vertex ∨ N.kind c = .edge := fun c => by
    cases hk : N.kind c with
    | vertex => simp
    | edge => simp
    | pair b => exact isEmptyElim b
    | bulkField b => exact isEmptyElim b
    | boundaryVertex y => exact absurd y.2.1 (by simp [hX])
    | boundaryField b => exact isEmptyElim b
  have h3 := NetworkSanity.three_mul_vertices hN hX
  obtain ⟨c₀⟩ : Nonempty (Fin N.graph.coupons) := by
    by_contra hc₀
    rw [not_nonempty_iff] at hc₀
    refine NetworkSanity.not_isFRS_of_isEmpty ⟨fun r => ?_⟩ hc₀ hN
    obtain ⟨c, -⟩ := NetworkSanity.ribbon_end_at_coupon hN r
    exact isEmptyElim c
  have some_of : ∀ K, 0 < Nat.card {c // N.kind c = K} → ∃ c, N.kind c = K := fun K hK =>
    let ⟨⟨c, hc⟩⟩ := (Nat.card_pos_iff.1 hK).1; ⟨c, hc⟩
  have pos_of : ∀ K, N.kind c₀ = K → 0 < Nat.card {c // N.kind c = K} := fun K hK =>
    Nat.card_pos_iff.2 ⟨⟨⟨c₀, hK⟩⟩, inferInstance⟩
  obtain ⟨⟨v, hv⟩, e', he'⟩ : (∃ c, N.kind c = .vertex) ∧ ∃ c, N.kind c = .edge := by
    rcases kinds c₀ with hk | hk
    · exact ⟨⟨c₀, hk⟩, some_of _ (by linarith [pos_of _ hk])⟩
    · exact ⟨some_of _ (by linarith [pos_of _ hk]), ⟨c₀, hk⟩⟩
  obtain ⟨w, hw, hwe⟩ := coupon v
  obtain ⟨w', hw', hwe'⟩ := coupon e'
  exact ⟨⟨w, hw, hwe.trans (by rw [hv]; rfl)⟩, w', hw', hwe'.trans (by rw [he']; rfl)⟩

/-- **Each network is realised**: on the sphere without insertions every network made by the
prescription is the graph of a cobordism of the construction, the shell between the two copies of
the sphere, which it crosses in the middle. -/
theorem exists_isFRSCobordism_of_network {N : Network (BareSphere.sheet k A)}
    (hN : N.IsFRS (BareSphere.double k A)) :
    ∃ M e, IsFRSCobordism (BareSphere.double k A) M ∧
      (BareSphere.double k A).IsConnectingManifold M.toBordismB e ∧
      FurtherTheory.FRSCorrelator.readFigure e M.graph.figure =
        (N.strandFigure (BareSphere.double k A).height, N.couponFigure) := by
  obtain ⟨Γ, h, hup, hT⟩ := FurtherTheory.FRSCorrelator.exists_planar hN
  exact ⟨_, _, FurtherTheory.FRSCorrelator.isFRSCobordism_shellGraph hN h hup hT,
    FurtherTheory.FRSCorrelator.isConnectingManifold_shell,
    FurtherTheory.FRSCorrelator.readFigure_shellGraph h hup hT⟩

/-- **An inner network**: the sphere without insertions has a cobordism of the construction, and
its graph has trivalent vertices inside the world sheet. -/
theorem exists_isFRSCobordism_sphere :
    ∃ M, IsFRSCobordism (BareSphere.double k A) M ∧
      (∃ w ∈ M.graph.figure.2, w.2 = Arrow.mk (vertexMorphism A)) ∧
        ∃ w ∈ M.graph.figure.2, w.2 = Arrow.mk (edgeMorphism A) := by
  obtain ⟨N, hN⟩ := exists_isFRS_network (BareSphere.double k A)
  obtain ⟨M, -, hM, -⟩ := exists_isFRSCobordism_of_network hN
  exact ⟨M, hM, vertices_isFRSCobordism_sphere hM⟩

/-- **One network, one cobordism**: on a world sheet without insertions the cobordisms of the
construction with one network are diffeomorphic, however they lie over the world sheet. -/
theorem isDiffeomorphic_of_network (hD : D.surface.marks = ∅)
    {M M' : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : M.weight = 0)
    (hM' : M'.weight = 0) {e : M.toBordismB.carrier → X.carrier × ℝ}
    {e' : M'.toBordismB.carrier → X.carrier × ℝ} (he : D.IsConnectingManifold M.toBordismB e)
    (he' : D.IsConnectingManifold M'.toBordismB e') (N : Network X)
    (h : FurtherTheory.FRSCorrelator.readFigure e M.graph.figure =
      (N.strandFigure D.height, N.couponFigure))
    (h' : FurtherTheory.FRSCorrelator.readFigure e' M'.graph.figure =
      (N.strandFigure D.height, N.couponFigure)) : M.IsDiffeomorphic M' :=
  FurtherTheory.FRSCorrelator.isDiffeomorphic_of_readFigure hD he he' (h.trans h'.symm)
    (hM.trans hM'.symm)

/-- **Bulk fields**: the sphere with a bulk field at each pole has a cobordism of the construction,
and both fields are morphisms of its coupons. -/
theorem exists_isFRSCobordism_bulk {l r : Bool → C} (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A)
    (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b)) :
    ∃ M, IsFRSCobordism (RoundSheets.sphereDouble φ hφ) M ∧
      ∀ b, ∃ w ∈ M.graph.figure.2, w.2 = Arrow.mk ((α_ (l b) A (r b)).inv ≫ φ b) := by
  obtain ⟨M, hM⟩ := FurtherTheory.FRSCorrelator.exists_isFRSCobordism_sphereDouble φ hφ
  exact ⟨M, hM, fun b => exists_coupon_bulkField hM b⟩

end

section

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {obj : DecoratedSurface C → ModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {unit : 𝟙_ (ModuleCat.{v} k) ≅ obj DecoratedSurface.empty} {D : Double X}
  {x : obj D.surface}

/-- **No choice and no anomaly enters**: if the maps have one value on all cobordisms of the
construction, as those of a theory do by `existsUnique_correlator`, its vector is the only
correlator, also for the maps that count weights with a factor `κ` for each unit. -/
theorem correlatorVector_anomaly_iff (κ : k)
    {M : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsFRSCobordism D M)
    (hmap : ∀ M', IsFRSCobordism D M' → map M' = map M) :
    IsCorrelatorVector (fun M => κ ^ M.weight • map M) unit D x ↔
      x = fillingVector map unit M := by
  have value : ∀ M', IsFRSCobordism D M' →
      fillingVector (fun M => κ ^ M.weight • map M) unit M' = fillingVector map unit M :=
    fun M' h => by simp [fillingVector, h.1, hmap M' h]
  exact ⟨fun ⟨M', hM', hx⟩ => hx.symm.trans (value M' hM'), fun h => ⟨M, hM, h ▸ value M hM⟩⟩

/-- The disc with one boundary field has a correlator in every theory. -/
theorem exists_isCorrelator_disc {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d) (M : Mod C A)
    (U : C) (ψ : boundaryFields k M M U) :
    ∃ (D : Double (SpiralDisc.sheet M U ψ)) (y : Z.obj D.surface), IsCorrelator Z D y := by
  obtain ⟨D, N, hN, -⟩ := exists_isFRSCobordism_disc M U ψ
  exact ⟨D, _, N, hN, rfl⟩

/-- A correlator in a theory is a vector `Z(M)(1)` of a cobordism of the construction. -/
theorem isCorrelator_iff {θ : 𝟭 C ≅ 𝟭 C} {d : k} {Z : RTTheory k θ d} {y : Z.obj D.surface} :
    IsCorrelator Z D y ↔ ∃ M, IsFRSCobordism D M ∧ (Z.unit.hom ≫ Z.map M).hom (1 : k) = y :=
  Iff.rfl

/-- In every theory the empty world sheet has one correlator, the vector of the empty filling of
weight `0`, whichever filling of the construction is taken. -/
theorem isCorrelator_empty_iff {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
    (y : Z.obj (EmptySheet.double k A).surface) :
    IsCorrelator Z (EmptySheet.double k A) y ↔
      y = fillingVector Z.map Z.unit (EmptySheet.filling k A 0) := by
  refine ⟨?_, fun h => h ▸ ⟨_, exists_isFRSCobordism_empty, rfl⟩⟩
  rintro ⟨M, hM, rfl⟩
  exact congrArg (fun F => (Z.unit.hom ≫ F).hom (1 : k))
    (Z.isGraphTQFT.1.map_congr _ _ (isDiffeomorphic_empty hM))

omit [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [FrobeniusObj A] in
/-- Cobordisms without points of equal weight are diffeomorphic. -/
theorem isDiffeomorphic_of_isEmpty {S T : DecoratedSurface C} (M M' : DecoratedCobordism S T)
    [IsEmpty M.toBordismB.carrier] [IsEmpty M'.toBordismB.carrier] (hw : M.weight = M'.weight) :
    M.IsDiffeomorphic M' := by
  refine ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
            contMDiff_toFun := fun x => isEmptyElim x
            contMDiff_invFun := fun x => isEmptyElim x },
    ⟨Manifold.Orientation.preserves_of_isEmpty _ _ _,
      ⟨1, one_pos, fun p => isEmptyElim (M.toBordismB.inCollar p)⟩,
      ⟨1, one_pos, fun p => isEmptyElim (M.toBordismB.outCollar p)⟩⟩, ?_, hw⟩
  refine Prod.ext ?_ ?_
  · ext z
    exact isEmptyElim z.1
  · ext w
    exact isEmptyElim (w.1 ⟨(0, 0), by simp [RibbonGraphB.unitSquare]⟩)

variable (k A) in
/-- The empty decorated surface as the double of the empty world sheet. -/
def emptyDouble : Double (EmptySheet.sheet k A) :=
  { EmptySheet.double k A with
    surface := DecoratedSurface.empty
    incl := ⟨isEmptyElim, continuous_of_discreteTopology⟩
    contMDiff_incl := fun s => isEmptyElim s
    injective_incl := fun s => isEmptyElim s
    injective_mfderiv_incl := fun s => isEmptyElim s
    range_incl := eq_of_subset_of_subset (fun _ ⟨s, _⟩ => isEmptyElim s)
      (fun p _ => isEmptyElim p.1)
    upper_orientation := fun s => isEmptyElim s
    lower_orientation := fun s => isEmptyElim s
    lagrangian_eq := by
      have : Subsingleton (AlgebraicTopology.singularCohomologyB ℝ
          (DecoratedSurface.empty (C := C)).surface.carrier ℝ 1) := by
        have := AlgebraicTopology.isEmpty_singularSimplex
          (X := (DecoratedSurface.empty (C := C)).surface.carrier) 1
        unfold AlgebraicTopology.singularCohomologyB
        infer_instance
      exact SetLike.ext fun a => iff_of_true
        (Subsingleton.elim a 0 ▸ zero_mem _) (Subsingleton.elim a 0 ▸ zero_mem _)
    marks_bulk := fun b => (b : Empty).elim
    marks_bulk_opposite := fun b => (b : Empty).elim
    marks_bdry := fun b => (b : Empty).elim
    marks_over := fun _ hm => (notMem_empty _ hm).elim }

/-- **Normalisation**: in every theory the correlator of the empty world sheet, on the empty
surface, is the unit vector, as the empty filling is the identity of the empty surface. -/
theorem isCorrelator_empty_eq_unit {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
    (y : Z.obj (DecoratedSurface.empty : DecoratedSurface C)) :
    IsCorrelator Z (emptyDouble k A) y ↔ y = Z.unit.hom.hom (1 : k) := by
  let I := RTTheoryTest.plainCylinder (S := (DecoratedSurface.empty : DecoratedSurface C))
    (T := DecoratedSurface.empty) rfl rfl (Diffeomorph.refl _ _ _)
    DecoratedSurface.empty.surface.orientation.preserves_diffeomorph_refl
  have hI : Z.map I = 𝟙 _ := Z.isGraphTQFT.1.map_id _ I
    (RTTheoryTest.isMappingCylinder_plainCylinder
      (S := (DecoratedSurface.empty : DecoratedSurface C)) (T := DecoratedSurface.empty) rfl rfl
      (Diffeomorph.refl _ _ _)
      DecoratedSurface.empty.surface.orientation.preserves_diffeomorph_refl)
  have : IsEmpty I.toBordismB.carrier :=
    ⟨fun z => isEmptyElim (α := (DecoratedSurface.empty (C := C)).surface.carrier) z.2⟩
  have hv : fillingVector Z.map Z.unit I = Z.unit.hom.hom (1 : k) := by
    rw [fillingVector, hI, Category.comp_id]
  constructor
  · rintro ⟨M, ⟨hw, e, -⟩, rfl⟩
    have : IsEmpty M.toBordismB.carrier := ⟨fun z => isEmptyElim (e z).1⟩
    rw [fillingVector, Z.isGraphTQFT.1.map_congr M I (isDiffeomorphic_of_isEmpty _ _ hw)]
    exact hv
  · rintro rfl
    exact ⟨I, isFRSCobordism_iff_of_isEmpty.2 ⟨rfl, isEmptyElim,
      ⟨fun z => isEmptyElim z, fun z => isEmptyElim z, fun z => isEmptyElim z,
        eq_of_subset_of_subset (fun _ ⟨z, _⟩ => isEmptyElim z) (fun p _ => isEmptyElim p.1),
        fun s => isEmptyElim (α := (DecoratedSurface.empty (C := C)).surface.carrier) s⟩⟩, hv⟩

/-- **The theory of `(C, θ, d)` is the source's one theory**: two theories give a correlator the
same numbers against every cofilling which closes it to a connected manifold, the invariant of the
closed graph times the anomaly. -/
theorem correlator_number_eq {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z Z' : RTTheory k θ d)
    {M : DecoratedCobordism DecoratedSurface.empty D.surface} (_ : IsFRSCobordism D M)
    {N : DecoratedCobordism D.surface DecoratedSurface.empty}
    {V : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty}
    (h : M.IsGluing N V) [hV : ConnectedSpace V.toBordismB.carrier] :
    Z.unit.inv.hom ((Z.map N).hom (fillingVector Z.map Z.unit M)) =
      Z'.unit.inv.hom ((Z'.map N).hom (fillingVector Z'.map Z'.unit M)) := by
  have number : ∀ W : RTTheory k θ d,
      W.unit.inv.hom ((W.map N).hom (fillingVector W.map W.unit M)) =
        (W.unit.hom ≫ W.map V ≫ W.unit.inv).hom (1 : k) := fun W => by
    rw [show W.map V = W.map M ≫ W.map N from W.isGraphTQFT.1.map_comp M N V h]
    rfl
  obtain ⟨T, hT, ⟨z, hz⟩, hval⟩ := Z.isGraphTQFT.2.2 V hV
  obtain ⟨T', hT', -, hval'⟩ := Z'.isGraphTQFT.2.2 V hV
  obtain rfl : T' = T := RibbonGraphB.InManifold.ext_figure (hT'.trans hT.symm)
  rw [number Z, number Z', hval z hz, hval' z hz]

end

section Sphere

open ComonObj FurtherTheory.FRSCorrelator

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {A : C} [FrobeniusObj A] {θ : 𝟭 C ≅ 𝟭 C} {d a : k}

/-- **The correlator of the sphere.**  For a special symmetric Frobenius algebra the sphere without
insertions has one correlator in every theory, whatever network is taken: the vector of the shell
between the two spheres without graph, times the dimension `a` of the algebra. -/
theorem isCorrelator_sphere_iff (Z : RTTheory k θ d) (hs : TensorCat.IsSymmetricAlgebra A θ ε[A])
    (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A) (ha : TensorCat.ribbonDim θ A = a • 𝟙 (𝟙_ C))
    (y : Z.obj (BareSphere.double k A).surface) :
    IsCorrelator Z (BareSphere.double k A) y ↔ y = a • fillingVector Z.map Z.unit plainShell := by
  have hθ := isRibbon_of_theory Z
  have hε : η[A] ≫ ε[A] = a • 𝟙 (𝟙_ C) :=
    (TensorCat.one_counit_eq_ribbonDim hθ.1 A ((isDeltaSeparableSymmetric_iff hθ A).2 ⟨hμΔ,
      (TensorCat.SymmetricFrobeniusModels.isSymmetricAlgebra_iff_pairing θ A ε[A]).1 hs⟩)).trans ha
  have value : ∀ y, IsCorrelator Z (BareSphere.double k A) y →
      y = a • fillingVector Z.map Z.unit plainShell := by
    rintro _ ⟨M, hM, rfl⟩
    exact fillingVector_of_isFRSCobordism Z hs hμΔ hε hM
  obtain ⟨M, hM, -⟩ := exists_isFRSCobordism_sphere (k := k) (A := A)
  exact ⟨value y, fun h => ⟨M, hM, (value _ ⟨M, hM, rfl⟩).trans h.symm⟩⟩

/-- It vanishes only if the dimension of the algebra does. -/
theorem isCorrelator_sphere_zero_iff (Z : RTTheory k θ d)
    (hs : TensorCat.IsSymmetricAlgebra A θ ε[A]) (hμΔ : Δ[A] ≫ μ[A] = 𝟙 A)
    (ha : TensorCat.ribbonDim θ A = a • 𝟙 (𝟙_ C)) :
    IsCorrelator Z (BareSphere.double k A) 0 ↔ a = 0 :=
  (isCorrelator_sphere_iff Z hs hμΔ ha 0).trans (eq_comm.trans (smul_eq_zero.trans
    (or_iff_left (fillingVector_plainShell_ne_zero Z))))

end Sphere

section Scalar

open TensorCat ScalarPoint

variable {q : Type} [Field q] {a : ScalarPoint q}

/-- **A value, whatever the choices.**  Where the scalars are the morphisms and the maps read the
numbers on the coupons, a world sheet with a cobordism of the construction has one correlator, the
product of all fields. -/
theorem correlator_scalar_iff {X : WorldSheet q a} {D : Double X}
    {M : DecoratedCobordism DecoratedSurface.empty D.surface} (hM : IsFRSCobordism D M) (x : q) :
    IsCorrelatorVector ScalarTheory.map ScalarTheory.unit D x ↔
      x = (∏ b, scalar (X.bulkField b)) * ∏ b, scalar (X.bdryField b) := by
  have value : ∀ M', IsFRSCobordism D M' → fillingVector ScalarTheory.map ScalarTheory.unit M' =
      (∏ b, scalar (X.bulkField b)) * ∏ b, scalar (X.bdryField b) := fun M' h => by
    rw [ScalarTheory.fillingVector_eq, ScalarTheory.couponNumber_eq_prod h]
  exact ⟨fun ⟨M', hM', hx⟩ => hx.symm.trans (value M' hM'), fun h => ⟨M, hM, h ▸ value M hM⟩⟩

/-- There the disc with two boundary fields has exactly one correlator, their product. -/
theorem correlator_scalar_pair_iff {M N : Mod (ScalarPoint q) a} {U U' : ScalarPoint q}
    (ψ : boundaryFields q M N U) (ψ' : boundaryFields q N M U') :
    ∃ W, IsFRSCobordism (TwoPointDisc.flatTurned ψ ψ') W ∧ ∀ x,
      IsCorrelatorVector ScalarTheory.map ScalarTheory.unit (TwoPointDisc.flatTurned ψ ψ') x ↔
        x = scalar ψ.1 * scalar ψ'.1 := by
  obtain ⟨W, hW⟩ := TwoPointDisc.exists_isFRSCobordism_flat ψ ψ'
  refine ⟨W, hW, fun x => (correlator_scalar_iff hW x).trans (Eq.congr_right ?_)⟩
  show (∏ b : Empty, _) * ∏ b : Bool, _ = _
  rw [Finset.prod_of_isEmpty, _root_.one_mul, Fintype.prod_bool]
  rfl

/-- **Isomorphic boundary conditions** give there one vector: that of the disc with two boundary
fields stays when isomorphisms carry its modules and fields to others. -/
theorem fillingVector_scalar_pair_congr {M N M' N' : Mod (ScalarPoint q) a} {U U' : ScalarPoint q}
    (f : M.X ≅ M'.X) (g : N.X ≅ N'.X) {ψ : boundaryFields q M N U} {ψ' : boundaryFields q N M U'}
    {φ : boundaryFields q M' N' U} {φ' : boundaryFields q N' M' U'}
    (hφ : (f.hom ▷ U) ≫ φ.1 = ψ.1 ≫ g.hom) (hφ' : (g.hom ▷ U') ≫ φ'.1 = ψ'.1 ≫ f.hom)
    {W : DecoratedCobordism DecoratedSurface.empty (TwoPointDisc.flatTurned ψ ψ').surface}
    {W' : DecoratedCobordism DecoratedSurface.empty (TwoPointDisc.flatTurned φ φ').surface}
    (hW : IsFRSCobordism (TwoPointDisc.flatTurned ψ ψ') W)
    (hW' : IsFRSCobordism (TwoPointDisc.flatTurned φ φ') W') :
    fillingVector ScalarTheory.map ScalarTheory.unit W =
      fillingVector ScalarTheory.map ScalarTheory.unit W' := by
  obtain ⟨-, -, h⟩ := correlator_scalar_pair_iff ψ ψ'
  obtain ⟨-, -, h'⟩ := correlator_scalar_pair_iff φ φ'
  have h1 : scalar f.hom * scalar φ.1 = scalar ψ.1 * scalar g.hom := hφ
  have h2 : scalar g.hom * scalar φ'.1 = scalar ψ'.1 * scalar f.hom := hφ'
  have hf : scalar f.hom * scalar f.inv = 1 := f.hom_inv_id
  have hg : scalar g.hom * scalar g.inv = 1 := g.hom_inv_id
  rw [(h _).1 ⟨W, hW, rfl⟩, (h' _).1 ⟨W', hW', rfl⟩]
  refine mul_left_cancel₀ (mul_ne_zero (left_ne_zero_of_mul_eq_one hf)
    (left_ne_zero_of_mul_eq_one hg)) ?_
  linear_combination -(scalar g.hom * scalar φ'.1) * h1 - scalar ψ.1 * scalar g.hom * h2

/-- There the sphere with two bulk fields has exactly one correlator, their product. -/
theorem correlator_scalar_bulk_iff {l r : Bool → ScalarPoint q} (φ : ∀ b, (l b ⊗ a) ⊗ r b ⟶ a)
    (hφ : ∀ b, φ b ∈ bulkFields q a (l b) (r b)) :
    ∃ W, IsFRSCobordism (RoundSheets.sphereDouble φ hφ) W ∧ ∀ x,
      IsCorrelatorVector ScalarTheory.map ScalarTheory.unit (RoundSheets.sphereDouble φ hφ) x ↔
        x = scalar (φ true) * scalar (φ false) := by
  obtain ⟨W, hW⟩ := FurtherTheory.FRSCorrelator.exists_isFRSCobordism_sphereDouble φ hφ
  refine ⟨W, hW, fun x => (correlator_scalar_iff hW x).trans (Eq.congr_right ?_)⟩
  show (∏ b : Bool, _) * ∏ b : Empty, _ = _
  rw [Fintype.prod_bool, Finset.prod_of_isEmpty, _root_.mul_one]
  rfl

end Scalar

end

end DefectTQFT.FRS.CorrelatorSanity
