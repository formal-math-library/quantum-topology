import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Split
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.StateFamily
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.ArcsComp

/-!
# Framed bordisms out of nothing are built from states and circles

Cutting off one component at a time, a framed 1-bordism from the empty object to framed points
with standard bases is, up to isomorphism, obtained by disjoint union and composition with arcs
over bijections from the identity of the empty object, turned coevaluations and standard circles.

## Main results

* `CobordismLow.FramedBordism.induction_out_of_empty`: a property of framed bordisms out of the
  empty object which is invariant under isomorphism, passes to disjoint unions and composites with
  arcs, and holds for the identity, for turned coevaluations and for standard circles, holds for
  all of those to standard framed points.
-/

open Set Function CategoryTheory Bicategory
open Canon.Bord2.Oriented (Point)

noncomputable section

namespace CobordismLow

namespace FramedPoints

/-- Framed points without points are the empty object. -/
theorem eq_empty_of_carrier {X : FramedPoints} (h : X.carrier = ∅) : X = empty := by
  obtain ⟨c, f, hf, hz⟩ := X
  obtain rfl : c = ∅ := h
  have : f = fun _ ↦ 0 := funext fun u ↦ hz u (Finset.notMem_empty u)
  subst this
  rfl

/-- A restriction of standard framed points is standard. -/
theorem IsStandard.restrict {X : FramedPoints} (hX : X.IsStandard) (s : Set Ambient) :
    (X.restrict s).IsStandard := fun u hu ↦ by
  obtain ⟨h₁, h₂⟩ := mem_restrict.1 hu
  rw [frame_restrict_of_mem h₂]
  exact hX u h₁

/-- The sign of a standard basis. -/
theorem detSign_standard (X : FramedPoints) (u : Ambient) (p : Point)
    (h : X.frame u = standardBasis p) :
    detSign (X.frameDet u) = Canon.Bord2.Oriented.pointSign p := by
  cases p
  · rw [detSign_of_pos (by simp [frameDet, frameMatrix, h, standardBasis, Matrix.det_fin_two])]
    rfl
  · rw [detSign_of_neg (by simp [frameDet, frameMatrix, h, standardBasis, Matrix.det_fin_two])]
    rfl

end FramedPoints

namespace FramedBordism

open FramedPoints FramedModel

variable {X X' : FramedPoints}

/-- Each point of the arcs over a bijection is joined to the start. -/
theorem exists_isPreconnected_mem_arcs_start (e : X.Bijection X') {x : ℝ × Ambient}
    (hx : x ∈ (arcs e).curve) :
    ∃ S, IsPreconnected S ∧ S ⊆ (arcs e).curve ∧ x ∈ S ∧ ∃ u, ((0 : ℝ), u) ∈ S := by
  set r := Relabelling.arcs e
  set u := r.posInv x with hu
  have hu' : u ∈ X.carrier := r.isFramedMap_inv.mapsTo (x := ((0 : ℝ), x)) hx
  have hc : Continuous fun t : ℝ ↦ (t, arcsPos e.toFun (t, u)) := by
    have h₁ : Continuous arcsSpread := contDiff_arcsSpread.continuous
    have h₂ : Continuous arcsProgress := contDiff_arcsProgress.continuous
    simp only [arcsPos, interpolate]
    fun_prop
  refine ⟨_, isPreconnected_range hc, ?_, ⟨x.1, ?_⟩, u, 0, ?_⟩
  · rintro _ ⟨t, rfl⟩
    change ((0 : ℝ), (t, arcsPos e.toFun (t, u))) ∈ (arcs e).toSurface.carrier
    rw [← Relabelling.pos_arcs e]
    exact r.mapsTo (q := ((0 : ℝ), (t, u))) hu'
  · refine Prod.ext rfl ?_
    change arcsPos e.toFun (x.1, u) = x.2
    rw [← Relabelling.pos_arcs e, hu]
    exact r.pos_posInv (q := ((0 : ℝ), x)) hx
  · change ((0 : ℝ), arcsPos e.toFun (0, u)) = _
    rw [arcsPos_of_le _ (by norm_num)]

variable {Y : FramedPoints}

/-- A connected bordism followed by arcs is connected. -/
theorem isPreconnected_comp_arcs {Z : FramedPoints} (M : FramedBordism X Y) (e : Y.Bijection Z)
    (hM : IsPreconnected M.curve) (hY : Y.carrier.Nonempty) :
    IsPreconnected (M.comp (arcs e)).curve := by
  change IsPreconnected (M.comp (arcs e)).oriented.toSubmanifold.carrier
  rw [oriented_comp]
  refine Canon.MooreBordism.isPreconnected_comp_right _ _ hM (fun q hq ↦ ?_) ?_
  · obtain ⟨S, hS, hSA, hqS, u, hu⟩ := exists_isPreconnected_mem_arcs_start e hq
    exact ⟨S, hS, hSA, hqS, u, hu⟩
  · obtain ⟨y, hy⟩ := hY
    exact ⟨y, hy⟩

/-- Two points with the standard bases of the two kinds are in bijection with the standard
pair. -/
theorem nonempty_pairEnd_bijection {a b : Ambient} (hY : ∀ u, u ∈ Y.carrier ↔ u = a ∨ u = b)
    (hne : a ≠ b) (ha : Y.frame a = standardBasis .plus)
    (hb : Y.frame b = standardBasis .minus) : Nonempty (pairEnd.Bijection Y) := by
  classical
  have h0 : (0 : Ambient) ≠ Canon.firstAxis := fun h ↦ by
    simpa [Canon.firstCoord_firstAxis] using congrArg Canon.firstCoord h
  refine ⟨⟨{
    toFun := fun u ↦ ⟨if (u : Ambient) = 0 then a else b, (hY _).2 (by split_ifs <;> simp)⟩
    invFun := fun v ↦ ⟨if (v : Ambient) = a then 0 else Canon.firstAxis,
      mem_pairEnd.2 (by split_ifs <;> simp)⟩
    left_inv := fun u ↦ Subtype.ext ?_
    right_inv := fun v ↦ Subtype.ext ?_ }, fun u ↦ ?_⟩⟩
  · rcases mem_pairEnd.1 u.2 with e | e <;> simp [e, h0.symm, hne.symm]
  · rcases (hY _).1 v.2 with e | e <;> simp [e, h0.symm, hne.symm]
  · rcases mem_pairEnd.1 u.2 with e | e
    · change Y.frame (if (u : Ambient) = 0 then a else b) = _
      rw [if_pos e, ha, e, ← zero_smul ℝ Canon.firstAxis, frame_pairEnd 0 (Or.inl rfl)]
      simp [standardBasis]
    · change Y.frame (if (u : Ambient) = 0 then a else b) = _
      rw [if_neg (e ▸ h0.symm), hb, e, ← one_smul ℝ Canon.firstAxis, frame_pairEnd 1 (Or.inr rfl)]
      simp [standardBasis]
      norm_num

/-- A bordism out of the empty object is, up to isomorphism, the disjoint union between arcs of
its parts, which are bordisms out of the empty object. -/
theorem exists_iso_disjUnion_parts (M : FramedBordism FramedPoints.empty Y)
    {U : Set (ℝ × Ambient)} (hU : IsOpen U) (hC : IsClosed (M.curve ∩ U)) :
    ∃ (Y₁ Y₂ : FramedPoints) (M₁ : FramedBordism FramedPoints.empty Y₁)
      (M₂ : FramedBordism FramedPoints.empty Y₂)
      (e : FramedPoints.empty.Bijection (FramedPoints.empty.disjUnion FramedPoints.empty))
      (e' : Y.Bijection (Y₁.disjUnion Y₂)),
      (Y.IsStandard → Y₁.IsStandard ∧ Y₂.IsStandard) ∧ M₁.curve = M.curve ∩ U ∧
        M₂.curve = M.curve ∩ (M.curve ∩ U)ᶜ ∧
        Nonempty (M ≅ (arcs e).comp ((M₁.disjUnion M₂).comp (arcs e'.symm))) := by
  have key : ∀ {A B : FramedPoints}, A = FramedPoints.empty → B = FramedPoints.empty →
      ∀ {Y₁ Y₂ : FramedPoints} (M₁ : FramedBordism A Y₁) (M₂ : FramedBordism B Y₂)
      (e : FramedPoints.empty.Bijection (A.disjUnion B)) (e' : Y.Bijection (Y₁.disjUnion Y₂)),
      (Y.IsStandard → Y₁.IsStandard ∧ Y₂.IsStandard) → M₁.curve = M.curve ∩ U →
      M₂.curve = M.curve ∩ (M.curve ∩ U)ᶜ →
      Nonempty (M ≅ (arcs e).comp ((M₁.disjUnion M₂).comp (arcs e'.symm))) →
      ∃ (Y₁ Y₂ : FramedPoints) (M₁ : FramedBordism FramedPoints.empty Y₁)
        (M₂ : FramedBordism FramedPoints.empty Y₂)
        (e : FramedPoints.empty.Bijection (FramedPoints.empty.disjUnion FramedPoints.empty))
        (e' : Y.Bijection (Y₁.disjUnion Y₂)),
        (Y.IsStandard → Y₁.IsStandard ∧ Y₂.IsStandard) ∧ M₁.curve = M.curve ∩ U ∧
          M₂.curve = M.curve ∩ (M.curve ∩ U)ᶜ ∧
          Nonempty (M ≅ (arcs e).comp ((M₁.disjUnion M₂).comp (arcs e'.symm))) := by
    intro A B hA hB Y₁ Y₂ M₁ M₂ e e' hs h₁ h₂ h
    subst hA hB
    exact ⟨Y₁, Y₂, M₁, M₂, e, e', hs, h₁, h₂, h⟩
  refine key ?_ ?_ (M.part U hU hC)
    (M.part (M.coPart U) hC.isOpen_compl (M.isClosed_curve_inter_coPart hU))
    M.splitSource M.splitTarget (fun h ↦ ⟨h.restrict _, h.restrict _⟩) rfl rfl
    (M.nonempty_iso_split hU hC) <;>
  exact eq_empty_of_carrier (Finset.eq_empty_of_forall_notMem fun u hu ↦
    Finset.notMem_empty u (FramedPoints.mem_restrict.1 hu).1)

variable (P : ∀ {Y : FramedPoints}, FramedBordism FramedPoints.empty Y → Prop)
  (iso' : ∀ {Y : FramedPoints} {M N : FramedBordism FramedPoints.empty Y},
    Nonempty (M ≅ N) → P M → P N)
  (arcs' : ∀ {Y Z : FramedPoints} {M : FramedBordism FramedPoints.empty Y} (e : Y.Bijection Z),
    P M → P (M.comp (arcs e)))
  (state' : ∀ n : ℤ, P (FramedModel.stateTurn n))
  (circle' : ∀ n : ℤ, P (FramedModel.circleTurn n))

include iso' arcs' state' circle' in
/-- A connected bordism out of the empty object to standard framed points has the property. -/
theorem of_isPreconnected_out_of_empty (hY : Y.IsStandard)
    (M : FramedBordism FramedPoints.empty Y) (hM : IsPreconnected M.curve)
    (hne : M.curve.Nonempty) : P M := by
  have hX : ∀ w, ¬ M.oriented.IsEnd (.inl w) := fun w hw ↦ Finset.notMem_empty w hw
  by_cases hz : ∃ z, M.oriented.IsEnd z
  · obtain ⟨z, hz⟩ := hz
    obtain ⟨z', hl⟩ := M.oriented.exists_linked hz
    have hz' : M.oriented.IsEnd z' := by
      obtain ⟨δ, hδ, h₁, -⟩ := hl.symm
      exact (h₁.isEnd hδ).2.1
    rcases z with x | y
    · exact absurd hz (hX x)
    rcases z' with x' | y'
    · exact absurd hz' (hX x')
    have hne' : y ≠ y' := fun h ↦ hl.ne (congrArg Sum.inr h)
    have hy : y ∈ Y.carrier := hz
    have hy' : y' ∈ Y.carrier := hz'
    have hcar : ∀ u, u ∈ Y.carrier ↔ u = y ∨ u = y' := fun u ↦
      ⟨fun hu ↦ (Canon.MooreBordism.ends_eq_of_isPreconnected hM hl
          (show M.oriented.IsEnd (.inr u) from hu)).imp
            (fun h ↦ Sum.inr_injective h) fun h ↦ Sum.inr_injective h,
        by rintro (rfl | rfl) <;> assumption⟩
    obtain ⟨p, hp⟩ := hY y hy
    obtain ⟨p', hp'⟩ := hY y' hy'
    have hs := (hl.hasSign_eq (Y.hasSign_orientedPoints hy _)
      (Y.hasSign_orientedPoints hy' _)).1 rfl
    rw [detSign_standard Y y p hp, detSign_standard Y y' p' hp'] at hs
    obtain ⟨e⟩ : Nonempty (pairEnd.Bijection Y) := by
      cases p <;> cases p'
      · exact absurd hs (by decide)
      · exact nonempty_pairEnd_bijection hcar hne' hp hp'
      · exact nonempty_pairEnd_bijection (fun u ↦ (hcar u).trans or_comm) hne'.symm hp' hp
      · exact absurd hs (by decide)
    obtain ⟨n, ⟨i⟩⟩ := exists_iso_stateTurn (M.comp (arcs e.symm))
      (M.isPreconnected_comp_arcs e.symm hM ⟨y, hy⟩) (by
        obtain ⟨u, hu⟩ := hne
        change (M.comp (arcs e.symm)).oriented.toSubmanifold.carrier.Nonempty
        rw [oriented_comp]
        exact ⟨_, Canon.MooreBordism.mapsTo_min_comp M.oriented (arcs e.symm).oriented hu⟩)
    obtain ⟨j⟩ := nonempty_id_iso_arcs_comp_arcs e.symm
    rw [show e.symm.symm = e from FramedPoints.Bijection.ext fun _ ↦ rfl] at j
    refine iso' ⟨?_⟩ (arcs' e (state' n))
    let f : FramedPoints.empty ⟶ Y := M
    let a : Y ⟶ pairEnd := arcs e.symm
    let b : pairEnd ⟶ Y := arcs e
    let j' : a ≫ b ≅ 𝟙 Y := j.symm
    let k : (stateTurn n : FramedPoints.empty ⟶ pairEnd) ≫ b ≅ f :=
      whiskerRightIso (i.symm : (stateTurn n : FramedPoints.empty ⟶ pairEnd) ≅ f ≫ a) b ≪≫
        α_ f a b ≪≫ whiskerLeftIso f j' ≪≫ ρ_ f
    exact k
  · push Not at hz
    obtain rfl : Y = FramedPoints.empty := eq_empty_of_carrier
      (Finset.eq_empty_of_forall_notMem fun u hu ↦ hz (.inr u) hu)
    obtain ⟨n, ⟨i⟩⟩ := exists_iso_circleTurn M hM hne
    exact iso' ⟨i.symm⟩ (circle' n)

include iso' arcs' state' circle' in
/-- A property of framed bordisms out of the empty object which is invariant under isomorphism,
passes to composites with arcs and to disjoint unions after arcs, and holds for the identity, the
turned coevaluations and the standard circles, holds for all bordisms from the empty object to
standard framed points. -/
theorem induction_out_of_empty (id' : P (FramedBordism.id FramedPoints.empty))
    (union' : ∀ {Y₁ Y₂ : FramedPoints} {M₁ : FramedBordism FramedPoints.empty Y₁}
      {M₂ : FramedBordism FramedPoints.empty Y₂}
      (e : FramedPoints.empty.Bijection (FramedPoints.empty.disjUnion FramedPoints.empty)),
      Y₁.IsStandard → Y₂.IsStandard → P M₁ → P M₂ →
        P ((arcs e).comp (M₁.disjUnion M₂)))
    (hY : Y.IsStandard) (M : FramedBordism FramedPoints.empty Y) : P M := by
  suffices ∀ n, ∀ {Y : FramedPoints}, Y.IsStandard → ∀ M : FramedBordism FramedPoints.empty Y,
      (connectedComponentIn M.curve '' M.curve).ncard ≤ n → P M from this _ hY M le_rfl
  clear hY M
  intro n
  have hfin : ∀ {Y : FramedPoints} (M : FramedBordism FramedPoints.empty Y),
      (connectedComponentIn M.curve '' M.curve).Finite := fun M ↦ M.oriented.finite_components
  induction n with
  | zero =>
    intro Y _ M hn
    have h0 : M.curve = ∅ := image_eq_empty.1 ((ncard_eq_zero (hfin M)).1 (Nat.le_zero.1 hn))
    obtain rfl : Y = FramedPoints.empty := eq_empty_of_carrier
      (Finset.eq_empty_of_forall_notMem fun u hu ↦
        (h0.subset (M.oriented.endPoint_mem (z := .inr u) hu)).elim)
    refine iso' ⟨FramedTwoCell.shapeIso _ M ?_⟩ id'
    have hM : ∀ q, q ∉ M.toSurface.carrier := fun q hq ↦
      (h0.subset ((M.mem_curve_iff q).2 hq)).elim
    have hI : ∀ q, q ∉ (FramedBordism.id FramedPoints.empty).toSurface.carrier := fun q hq ↦
      Finset.notMem_empty q.2.2 hq
    refine FramedSurface.eq_of_agreeOn_univ fun q _ ↦ ⟨iff_of_false (hI q) (hM q), ?_⟩
    rw [FramedSurface.frame_eq_zero _ q (hM q), FramedSurface.frame_eq_zero _ q (hI q)]
  | succ n ih =>
    intro Y hY M hn
    rcases eq_empty_or_nonempty M.curve with h0 | ⟨p, hp⟩
    · exact ih hY M (by simp [h0])
    set C := connectedComponentIn M.curve p
    have hCs : C ⊆ M.curve := connectedComponentIn_subset _ _
    have hCc : IsClosed C := M.oriented.isClosed_component p
    set U : Set (ℝ × Ambient) :=
      (⋃ D ∈ connectedComponentIn M.curve '' M.curve \ {C}, D)ᶜ
    have hUo : IsOpen U := by
      refine (((hfin M).sdiff (t := {C})).isClosed_biUnion fun D hD ↦ ?_).isOpen_compl
      obtain ⟨⟨q, -, rfl⟩, -⟩ := hD
      exact M.oriented.isClosed_component q
    have hinter : M.curve ∩ U = C := by
      refine Subset.antisymm (fun q hq ↦ ?_) fun q hq ↦ ⟨hCs hq, fun hq' ↦ ?_⟩
      · by_contra hqC
        exact hq.2 (mem_biUnion ⟨mem_image_of_mem _ hq.1,
          fun h ↦ hqC (h ▸ mem_connectedComponentIn hq.1)⟩ (mem_connectedComponentIn hq.1))
      · obtain ⟨D, ⟨⟨r, -, rfl⟩, hD⟩, hqD⟩ := mem_iUnion₂.1 hq'
        exact hD ((connectedComponentIn_eq hqD).trans (connectedComponentIn_eq hq).symm)
    have hC : IsClosed (M.curve ∩ U) := hinter.symm ▸ hCc
    obtain ⟨Y₁, Y₂, M₁, M₂, e, e', hst, h₁, h₂, ⟨i⟩⟩ := M.exists_iso_disjUnion_parts hUo hC
    obtain ⟨hY₁, hY₂⟩ := hst hY
    rw [hinter] at h₁ h₂
    have hM₁ : P M₁ := of_isPreconnected_out_of_empty P iso' arcs' state' circle' hY₁ M₁
      (h₁ ▸ isPreconnected_connectedComponentIn) (h₁ ▸ ⟨p, mem_connectedComponentIn hp⟩)
    have hM₂ : P M₂ := by
      refine ih hY₂ M₂ (Nat.le_of_lt_succ (lt_of_lt_of_le ?_ hn))
      rw [h₂]
      refine ncard_lt_ncard ((ssubset_iff_of_subset ?_).2 ⟨C, mem_image_of_mem _ hp, ?_⟩) (hfin M)
      · rintro _ ⟨q, hq, rfl⟩
        refine ⟨q, hq.1, Subset.antisymm ?_ (connectedComponentIn_mono q inter_subset_left)⟩
        refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn hq.1) fun r hr ↦
            ⟨connectedComponentIn_subset _ _ hr, fun hrC ↦ hq.2 ?_⟩
        have : connectedComponentIn M.curve q = C :=
          (connectedComponentIn_eq hr).trans (connectedComponentIn_eq hrC).symm
        exact this ▸ mem_connectedComponentIn hq.1
      · rintro ⟨q, hq, hqC⟩
        exact hq.2 (hqC ▸ mem_connectedComponentIn hq)
    refine iso' ⟨?_⟩ (arcs' e'.symm (union' e hY₁ hY₂ hM₁ hM₂))
    let f : FramedPoints.empty ⟶ FramedPoints.empty.disjUnion FramedPoints.empty := arcs e
    let g : FramedPoints.empty.disjUnion FramedPoints.empty ⟶ Y₁.disjUnion Y₂ := M₁.disjUnion M₂
    let h : Y₁.disjUnion Y₂ ⟶ Y := arcs e'.symm
    let m : FramedPoints.empty ⟶ Y := M
    let k : (f ≫ g) ≫ h ≅ m := α_ f g h ≪≫ (i.symm : f ≫ g ≫ h ≅ m)
    exact k

end FramedBordism

end CobordismLow
