/-
The count of one class of faces on the band ends.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.EndPolygons
import Canon.Lemmas.LowDimensionalTopology.Tower.Compression.ComplexityBound

/-!
# One class of faces on the band ends

A class of polygons on the band ends of a two-sided pattern is the copy of one component of the
pattern on one side: its corners, sides and polygons are the points, arcs and curves of the
component.  So their alternating count is the Euler characteristic of the component, which is at
most two and at least one less the complexity of the pattern.

## Main results

* `LowDimensionalTopology.Tower.natAbs_endClass_le_complexity`: the alternating count of a class.

This file contains auxiliary lemmas only.
-/

open Set NormalSurface TetrahedralGluing NormalSurfaces NormalSurfaces.Retriangulate
  NormalSurfaces.Haken.Hierarchy NormalSurfaces.Knottedness
  NormalSurfaces.Knottedness.PatternedComplex NormalSurfaces.FlagMove FlagSurface StateCircles
  Manifold3
open NormalSurfaces.Knottedness.Simplicial (EdgeDart far apex ends_ne ends_flip_rot)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The values of a map whose fibres are classes are as many as the classes. -/
theorem ncard_eq_card_quotient {K α : Type*} {S : Setoid K} {f : K → α} {A : Set α}
    (hA : A = range f) (hf : ∀ a b, f a = f b ↔ S a b) : A.ncard = Nat.card (Quotient S) := by
  rw [hA, ← Nat.card_coe_set_eq]
  exact Nat.card_congr ((Setoid.quotientKerEquivRange f).symm.trans
    (Quotient.congr (Equiv.refl K) hf))

/-- The edges of a face without one corner are one. -/
theorem eq_of_apex_flip_eq : ∀ z z' : EdgeDart, apex z = apex z' →
    apex (Simplicial.flip z) = apex (Simplicial.flip z') → z = z' := by decide +kernel

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {x : Fin n × Fin 10 → ℕ} (h : IsStageData V)
  (hx : IsLabelledNumbers V x) {s : Point (h.edgePoints x) → Bool}
  (hs : (h.numbersPattern hx).IsCoorientation s) (hlink : IsEdgeLinked V)

include hs

/-- An arc seen from another point with the same two ends is that arc. -/
theorem eq_of_arc_spot_eq {g r : Point (h.edgePoints x)} {b : Bool}
    (ht : (h.dartCoord g.1).1 = (h.dartCoord r.1).1)
    (h₁ : bandSpot h s g b = bandSpot h s r b)
    (h₂ : bandSpot h s ((h.numbersPattern hx).arc g) b =
      bandSpot h s ((h.numbersPattern hx).arc r) b) : r = g := by
  set P := h.numbersPattern hx
  obtain ⟨hgt, hga⟩ := eq_of_sameRegion_simplicial (P.sameRegion_arc g)
  obtain ⟨hrt, hra⟩ := eq_of_sameRegion_simplicial (P.sameRegion_arc r)
  rcases eq_or_eq_flipPoint h hx hs h₁ ht with e | e
  · exact e
  exfalso
  have er : h.dartCoord r.1 = ((h.dartCoord g.1).1, Simplicial.flip (h.dartCoord g.1).2) := by
    rw [e, Pattern.fst_flipPoint, h.dartCoord_flip]
  have hga' : apex (h.dartCoord (P.arc g).1).2 = apex (h.dartCoord g.1).2 := hga
  have hra' : apex (h.dartCoord (P.arc r).1).2 = apex (Simplicial.flip (h.dartCoord g.1).2) := by
    have : apex (h.dartCoord (P.arc r).1).2 = apex (h.dartCoord r.1).2 := hra
    rwa [er] at this
  rcases eq_or_eq_flipPoint h hx hs h₂ (hgt.trans (ht.trans hrt.symm)) with e' | e'
  · rw [e'] at hra'
    exact apex_flip_ne _ (hra'.symm.trans hga')
  · have : apex (Simplicial.flip (h.dartCoord (P.arc g).1).2) =
        apex (Simplicial.flip (h.dartCoord g.1).2) := by
      rw [← hra', e', Pattern.fst_flipPoint, h.dartCoord_flip]
    have hd : (h.dartCoord (P.arc g).1).2 = (h.dartCoord g.1).2 :=
      eq_of_apex_flip_eq _ _ hga' this
    exact (isArcSystem_triangleArc h.next_next_next_simplicialComplex (h.edgePoints_eq x)
      h.next_simplicialComplex_ne).dart_ne g
      ((Simplicial.edgeDartEquiv n).injective (Prod.ext hgt hd))

include hlink

/-- **Sides with one pair of ends are over one arc.** -/
theorem circleSetoid_of_endSide_eq {p q : Point (h.edgePoints x)} {b b' : Bool}
    (he : ({bandSpot h s p b, bandSpot h s ((h.numbersPattern hx).arc p) b} : Set (Fin N → ℝ)) =
      {bandSpot h s q b', bandSpot h s ((h.numbersPattern hx).arc q) b'}) :
    b = b' ∧ circleSetoid (h.numbersPattern hx).arc (h.numbersPattern hx).gluePoint p q := by
  classical
  set P := h.numbersPattern hx
  obtain ⟨r, hrq, h₁, h₂⟩ : ∃ r, circleSetoid P.arc P.gluePoint r q ∧
      bandSpot h s p b = bandSpot h s r b' ∧
      bandSpot h s (P.arc p) b = bandSpot h s (P.arc r) b' := by
    have hp : bandSpot h s p b ∈ ({bandSpot h s q b', bandSpot h s (P.arc q) b'} :
        Set (Fin N → ℝ)) := he ▸ Set.mem_insert _ _
    have hap : bandSpot h s (P.arc p) b ∈ ({bandSpot h s q b', bandSpot h s (P.arc q) b'} :
        Set (Fin N → ℝ)) := he ▸ Set.mem_insert_of_mem _ rfl
    have hne := bandSpot_arc_ne h hx hs p b b
    rcases hp with e | e <;> rcases hap with e' | e'
    · exact absurd (e.trans e'.symm) hne
    · exact ⟨q, Setoid.refl' _ _, e, e'⟩
    · exact ⟨P.arc q, Setoid.symm' _ (circleSetoid_left _ _ q), e, by rw [P.arc_arc]; exact e'⟩
    · exact absurd (e.trans e'.symm) hne
  obtain ⟨rfl, -⟩ := (bandSpot_eq_iff h hx hlink hs).1 h₁
  refine ⟨rfl, Setoid.trans' _ ?_ hrq⟩
  by_cases ht : (h.dartCoord p.1).1 = (h.dartCoord r.1).1
  · rw [eq_of_arc_spot_eq h hx hs ht h₁ h₂]
  -- the other tetrahedron has the face of the arc
  obtain ⟨hat, haa⟩ := eq_of_sameRegion_simplicial (P.sameRegion_arc p)
  obtain ⟨hrt, -⟩ := eq_of_sameRegion_simplicial (P.sameRegion_arc r)
  have hsub : ∀ d, d ≠ apex (h.dartCoord p.1).2 →
      V (h.dartCoord p.1).1 d ∈ range (V (h.dartCoord r.1).1) := by
    intro d hd
    have hne : (h.dartCoord (P.arc p).1).2 ≠ (h.dartCoord p.1).2 := fun g =>
      (isArcSystem_triangleArc h.next_next_next_simplicialComplex (h.edgePoints_eq x)
        h.next_simplicialComplex_ne).dart_ne p
        ((Simplicial.edgeDartEquiv n).injective (Prod.ext hat g))
    have key : ∀ (p' r' : Point (h.edgePoints x)), bandSpot h s p' b = bandSpot h s r' b →
        (h.dartCoord p'.1).1 = (h.dartCoord p.1).1 →
        (h.dartCoord r'.1).1 = (h.dartCoord r.1).1 →
        (d = (h.dartCoord p'.1).2.1 ∨ d = far (h.dartCoord p'.1).2) →
        V (h.dartCoord p.1).1 d ∈ range (V (h.dartCoord r.1).1) := by
      intro p' r' e hp' hr' hd'
      rw [← hp', ← hr']
      obtain ⟨c, hc, -⟩ := exists_label_of_ne_zero hx.label_injective e fun g => by
        have := ((spotBary_spec h s p' b).2 d).1 g
        exact hd'.elim this.1 this.2
      exact ⟨c, hc⟩
    rcases ends_of_apex_eq _ _ haa hne d hd with e | e | e | e
    exacts [key p r h₁ rfl rfl (Or.inl e), key p r h₁ rfl rfl (Or.inr e),
      key _ _ h₂ hat hrt (Or.inl e), key _ _ h₂ hat hrt (Or.inr e)]
  obtain ⟨a', hm⟩ := h.exists_matched_of_subset ht hsub
  have hk : h.simplicialComplex.kind p.1 = .glued := kind_of_matched hm
  obtain ⟨c, hc, hg₁, -⟩ := exists_matched_glue hk
  obtain rfl : c = ((h.dartCoord r.1).1, a') := h.matched_unique _ _ _ hc hm
  have hgt : (h.dartCoord (P.gluePoint p).1).1 = (h.dartCoord r.1).1 := by
    rw [Pattern.fst_gluePoint]
    exact hg₁
  have := eq_of_arc_spot_eq h hx hs hgt ((bandSpot_gluePoint h hx hs p b).trans h₁)
    (by rw [show P.arc (P.gluePoint p) = P.gluePoint (P.arc p) from P.arc_gluePoint p]
        exact (bandSpot_gluePoint h hx hs _ b).trans h₂)
  rw [this]
  exact circleSetoid_right _ _ p

variable {σ : Fin n → Fin 7 → ℕ → Bool} (hσ : h.sideSign hx σ = s)
include hσ

/-- **The alternating count of a class on the band ends** is that of one component. -/
theorem natAbs_endClass_le_complexity (C : EndClass V x) :
    ({E ∈ endFaces V x 1 | ∃ D : endFaces V x 2, Quotient.mk _ D = C ∧ E ⊆ D.1}.ncard -
      ({E ∈ endFaces V x 0 | ∃ D : endFaces V x 2, Quotient.mk _ D = C ∧ E ⊆ D.1}.ncard : ℤ) -
      {D : endFaces V x 2 | Quotient.mk _ D = C}.ncard).natAbs ≤
        (h.numbersPattern hx).complexity + 2 := by
  classical
  set P := h.numbersPattern hx
  set S := flagSetoid P.arc P.flipPoint P.gluePoint
  have hSflip : circleSetoid P.flipPoint P.gluePoint ≤ S := le_sup_right
  have hScurve : circleSetoid P.arc P.flipPoint ≤ S := le_sup_left
  have hSside : circleSetoid P.arc P.gluePoint ≤ S :=
    circleSetoid_le (fun z => flagSetoid_apply₀ _ _ _ z) fun z => flagSetoid_apply₂ _ _ _ z
  -- the faces over the flags
  have hpolyEx : ∀ (p : Point (h.edgePoints x)) (b : Bool), ∃ D : endFaces V x 2,
      (D.1 : Set (Fin N → ℝ)) = (fun r => bandSpot h s r b) '' {r | P.SameCurve p r} ∧
      faceSupport D.1 = Finset.univ.image (V (h.dartCoord p.1).1) := by
    intro p b
    obtain ⟨c, q, hc, ⟨i, hi⟩, hpoly⟩ := exists_endPolygon h hx hσ p b
    have hS₀ : ∃ j, ({Sum.inr q} : Finset (Fin 4 ⊕ PositionSide c.2)) ⊆ positionSides c j :=
      ⟨i, Finset.singleton_subset_iff.2 hi⟩
    refine ⟨⟨_, (faceSet_mem_endFaces_iff hx (Finset.mem_singleton_self _) hS₀ 2).2 (by simp)⟩,
      hpoly, ?_⟩
    rw [faceSupport_faceSet hx hS₀, ← hc]
    congr 1
  choose poly hpoly hpolySupp using hpolyEx
  have hsideEx : ∀ (p : Point (h.edgePoints x)) (b : Bool), ∃ E : endFaces V x 1,
      (E.1 : Set (Fin N → ℝ)) = {bandSpot h s p b, bandSpot h s (P.arc p) b} := fun p b => by
    obtain ⟨E, hE, e⟩ := exists_endSide h hx hσ hs p b
    exact ⟨⟨E, hE⟩, e⟩
  choose side hside using hsideEx
  have hmem : ∀ {p r : Point (h.edgePoints x)} {b b' : Bool},
      bandSpot h s r b' ∈ (poly p b).1 → b' = b ∧ S p r := by
    intro p r b b' hw
    obtain ⟨r', hr', e⟩ := (hpoly p b).subset (Finset.mem_coe.2 hw)
    obtain ⟨hb, hc⟩ := (bandSpot_eq_iff h hx hlink hs).1 e
    exact ⟨hb.symm, Setoid.trans' _ (hScurve hr') (hSflip hc)⟩
  -- polygons
  have hpolyEq : ∀ p q b b', poly p b = poly q b' → b = b' ∧ P.SameCurve p q := by
    intro p q b b' e
    obtain ⟨r, hr, e'⟩ := ((hpoly q b').symm.trans ((congrArg (fun D : endFaces V x 2 =>
      (D.1 : Set (Fin N → ℝ))) e).symm.trans (hpoly p b))).superset
        ⟨p, (Setoid.refl' _ p : P.SameCurve p p), rfl⟩
    obtain ⟨hb, -⟩ := (bandSpot_eq_iff h hx hlink hs).1 e'
    refine ⟨hb.symm, ?_⟩
    have hsupp := (hpolySupp p b).symm.trans
      ((congrArg (fun D : endFaces V x 2 => faceSupport D.1) e).trans (hpolySupp q b'))
    have ht : (h.dartCoord p.1).1 = (h.dartCoord q.1).1 := hx.eq_of_range_eq _ _ (by
      simpa [← Set.image_univ] using congrArg (fun F : Finset (Fin N) => (F : Set (Fin N))) hsupp)
    have hrt := ((h.sameCurve_numbersPattern_iff hx q r).1 hr).1
    rcases eq_or_eq_flipPoint h hx hs e' (hrt.symm.trans ht.symm) with g | g
    · exact (g ▸ hr : P.SameCurve q p).symm
    · exact Setoid.trans' _ (g ▸ circleSetoid_right P.arc P.flipPoint r : P.SameCurve r p).symm
        (Setoid.symm' _ hr)
  have hpolyOf : ∀ D : endFaces V x 2, ∃ p b, poly p b = D := fun D => by
    obtain ⟨p, b, e⟩ := exists_eq_endPolygon h hx hσ D.2
    exact ⟨p, b, Subtype.ext (Finset.coe_injective ((hpoly p b).trans e.symm))⟩
  have hsideOf : ∀ E ∈ endFaces V x 1, ∃ p b, (side p b).1 = E := fun E hE => by
    obtain ⟨p, b, e⟩ := exists_eq_endSide h hx hσ hs hE
    exact ⟨p, b, Finset.coe_injective ((hside p b).trans e.symm)⟩
  have hside_sub : ∀ p b, (side p b).1 ⊆ (poly p b).1 := fun p b w hw => by
    have := (hside p b).subset (Finset.mem_coe.2 hw)
    refine Finset.mem_coe.1 ((hpoly p b).superset ?_)
    rcases this with rfl | rfl
    · exact ⟨p, (Setoid.refl' _ p : P.SameCurve p p), rfl⟩
    · exact ⟨P.arc p, circleSetoid_left _ _ p, rfl⟩
  have hside_mem : ∀ p b, bandSpot h s p b ∈ (side p b).1 := fun p b =>
    Finset.mem_coe.1 ((hside p b).superset (Set.mem_insert _ _))
  -- neighbouring polygons are over one component
  let cls : endFaces V x 2 → EndClass V x := Quotient.mk _
  have hclassTo : ∀ {p q b}, S p q → cls (poly p b) = cls (poly q b) := by
    intro p q b hpq
    have hcurve : ∀ {p q}, P.SameCurve p q → poly p b = poly q b := fun {p q} hpq => by
      refine Subtype.ext (Finset.coe_injective (((hpoly p b).trans ?_).trans (hpoly q b).symm))
      refine congrArg _ (Set.ext fun r => ⟨fun hr => Setoid.trans' _ (Setoid.symm' _ hpq) hr,
        fun hr => Setoid.trans' _ hpq hr⟩)
    refine flagSetoid_le (r := Setoid.ker fun z => cls (poly z b)) (fun z => ?_) (fun z => ?_)
      (fun z => ?_) hpq
    · exact congrArg cls (hcurve (circleSetoid_left _ _ z))
    · exact congrArg cls (hcurve (circleSetoid_right _ _ z))
    · refine Quotient.sound (Relation.EqvGen.rel _ _
        ⟨(side z b).1, (side z b).2, hside_sub z b, ?_⟩)
      have e : (side (P.gluePoint z) b).1 = (side z b).1 := Finset.coe_injective (by
        rw [hside, hside, bandSpot_gluePoint h hx hs,
          show P.arc (P.gluePoint z) = P.gluePoint (P.arc z) from P.arc_gluePoint z,
          bandSpot_gluePoint h hx hs])
      exact e ▸ hside_sub _ b
  have hclassFrom : ∀ {p q b b'}, cls (poly p b) = cls (poly q b') → b = b' ∧ S p q := by
    intro p q b b' e
    choose flag bit hflag using hpolyOf
    let key : endFaces V x 2 → Bool × Quotient S := fun D =>
      (bit D, Quotient.mk S (flag D))
    have hkey : ∀ p b, key (poly p b) = (b, Quotient.mk S p) := fun p b => by
      obtain ⟨hb, hp⟩ := hpolyEq _ _ _ _ (hflag (poly p b))
      exact Prod.ext hb (Quotient.sound (hScurve hp))
    have hrel : ∀ D D' : endFaces V x 2, Relation.EqvGen (fun D D' : endFaces V x 2 =>
        ∃ E ∈ endFaces V x 1, E ⊆ D.1 ∧ E ⊆ D'.1) D D' → key D = key D' := by
      intro D D' hDD
      induction hDD with
      | rel D D' hE =>
        obtain ⟨E, hE, hED, hED'⟩ := hE
        obtain ⟨r, c, rfl⟩ := hsideOf E hE
        have hval : ∀ F : endFaces V x 2, (side r c).1 ⊆ F.1 → key F = (c, Quotient.mk S r) := by
          intro F hF
          obtain ⟨p', b', rfl⟩ : ∃ p b, poly p b = F := ⟨_, _, hflag F⟩
          obtain ⟨h₁, h₁'⟩ := hmem (hF (hside_mem r c))
          rw [hkey, ← h₁]
          exact Prod.ext rfl (Quotient.sound h₁')
        rw [hval D hED, hval D' hED']
      | refl => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    have := hrel _ _ (Quotient.exact e)
    rw [hkey, hkey] at this
    exact ⟨(Prod.ext_iff.1 this).1, Quotient.exact (Prod.ext_iff.1 this).2⟩
  obtain ⟨D₀, rfl⟩ := Quotient.mk_surjective C
  obtain ⟨p₀, b₀, rfl⟩ := hpolyOf D₀
  let K : Set (Point (h.edgePoints x)) := Component P.arc P.flipPoint P.gluePoint p₀
  have hin : ∀ (p : K), cls (poly p.1 b₀) = cls (poly p₀ b₀) := fun p =>
    (hclassTo (p := p₀) (q := p.1) p.2).symm
  have hmemK : ∀ {p b D}, cls D = cls (poly p₀ b₀) →
      bandSpot h s p b ∈ D.1 → b = b₀ ∧ p ∈ K := by
    intro p b D hD hw
    obtain ⟨p', b', rfl⟩ := hpolyOf D
    obtain ⟨rfl, hp'⟩ := hclassFrom hD
    obtain ⟨rfl, hp⟩ := hmem hw
    exact ⟨rfl, Setoid.trans' _ (Setoid.symm' _ hp') hp⟩
  have hF : {D : endFaces V x 2 | cls D = cls (poly p₀ b₀)}.ncard =
      numCircles (componentPerm₀ P.arc P.flipPoint P.gluePoint p₀)
        (componentPerm₁ P.arc P.flipPoint P.gluePoint p₀) := by
    refine ncard_eq_card_quotient (f := fun p : K => poly p.1 b₀) (Set.ext fun D => ?_)
      fun a c => ?_
    · refine ⟨fun hD => ?_, ?_⟩
      · obtain ⟨p, b, rfl⟩ := hpolyOf D
        obtain ⟨rfl, hp⟩ := hclassFrom hD
        exact ⟨⟨p, Setoid.symm' S hp⟩, rfl⟩
      · rintro ⟨p, rfl⟩
        exact hin p
    · rw [componentPerm₀, componentPerm₁, circleSetoid_subtypePerm, Setoid.comap_rel]
      refine ⟨fun e => (hpolyEq _ _ _ _ e).2, fun e => Subtype.ext (Finset.coe_injective ?_)⟩
      rw [hpoly, hpoly]
      exact congrArg _ (Set.ext fun r => ⟨fun hr => Setoid.trans' _ (Setoid.symm' _ e) hr,
        fun hr => Setoid.trans' _ e hr⟩)
  have hE : {E ∈ endFaces V x 1 |
      ∃ D : endFaces V x 2, cls D = cls (poly p₀ b₀) ∧ E ⊆ D.1}.ncard =
      numCircles (componentPerm₀ P.arc P.flipPoint P.gluePoint p₀)
        (componentPerm₂ P.arc P.flipPoint P.gluePoint p₀) := by
    refine ncard_eq_card_quotient (f := fun p : K => (side p.1 b₀).1) (Set.ext fun E => ?_)
      fun a c => ?_
    · refine ⟨?_, ?_⟩
      · rintro ⟨hE, D, hD, hED⟩
        obtain ⟨p, b, rfl⟩ := hsideOf E hE
        obtain ⟨rfl, hp⟩ := hmemK hD (hED (hside_mem p b))
        exact ⟨⟨p, hp⟩, rfl⟩
      · rintro ⟨p, rfl⟩
        exact ⟨(side p.1 b₀).2, _, hin p, hside_sub _ _⟩
    · rw [componentPerm₀, componentPerm₂, circleSetoid_subtypePerm, Setoid.comap_rel]
      refine ⟨fun e => ?_, fun e => ?_⟩
      · exact (circleSetoid_of_endSide_eq h hx hs hlink ((hside a.1 b₀).symm.trans
          ((congrArg (fun F : Finset (Fin N → ℝ) => (F : Set (Fin N → ℝ))) e).trans
            (hside c.1 b₀)))).2
      · refine circleSetoid_le (r := Setoid.ker fun z => (side z b₀).1) (fun z => ?_)
          (fun z => ?_) e
        · exact Finset.coe_injective (by rw [hside, hside, P.arc_arc, Set.pair_comm])
        · exact (Finset.coe_injective (by
            rw [hside, hside, bandSpot_gluePoint h hx hs,
              show P.arc (P.gluePoint z) = P.gluePoint (P.arc z) from P.arc_gluePoint z,
              bandSpot_gluePoint h hx hs]) : (side (P.gluePoint z) b₀).1 = (side z b₀).1).symm
  have hV : {E ∈ endFaces V x 0 |
      ∃ D : endFaces V x 2, cls D = cls (poly p₀ b₀) ∧ E ⊆ D.1}.ncard =
      numCircles (componentPerm₁ P.arc P.flipPoint P.gluePoint p₀)
        (componentPerm₂ P.arc P.flipPoint P.gluePoint p₀) := by
    refine ncard_eq_card_quotient
      (f := fun p : K => ({bandSpot h s p.1 b₀} : Finset (Fin N → ℝ))) (Set.ext fun E => ?_)
      fun a c => ?_
    · refine ⟨?_, ?_⟩
      · rintro ⟨hE, D, hD, hED⟩
        obtain ⟨w, rfl⟩ := exists_eq_singleton hx hE
        obtain ⟨p, b, rfl⟩ := hpolyOf D
        obtain ⟨r, -, rfl⟩ :=
          (hpoly p b).subset (Finset.mem_coe.2 (Finset.singleton_subset_iff.1 hED))
        obtain ⟨rfl, hp⟩ := hmemK hD (Finset.singleton_subset_iff.1 hED)
        exact ⟨⟨r, hp⟩, rfl⟩
      · rintro ⟨p, rfl⟩
        have hp := hside_sub p.1 b₀ (hside_mem p.1 b₀)
        exact ⟨singleton_mem_endFaces hx (poly p.1 b₀).2 hp, _, hin p,
          Finset.singleton_subset_iff.2 hp⟩
    · rw [componentPerm₁, componentPerm₂, circleSetoid_subtypePerm, Setoid.comap_rel,
        Finset.singleton_inj, bandSpot_eq_iff h hx hlink hs]
      simp [P]
  have hχ := classEuler_le_two P.isBorderedSurface p₀
  have hcx : (1 - classEuler P.arc P.flipPoint P.gluePoint p₀).toNat ≤ P.complexity := by
    rw [Pattern.complexity, flagComplexity,
      classEuler_eq (Setoid.symm' _ (Quotient.mk_out (s := S) p₀))]
    exact single_le_finsum
      (f := fun q : Quotient S => (1 - classEuler P.arc P.flipPoint P.gluePoint q.out).toNat)
      (Quotient.mk S p₀) (Set.toFinite _) fun q => Nat.zero_le _
  change ((_ : ℤ) - _ - _).natAbs ≤ _
  rw [show ({E ∈ endFaces V x 1 |
      ∃ D : endFaces V x 2, Quotient.mk _ D = Quotient.mk _ (poly p₀ b₀) ∧ E ⊆ D.1}.ncard) = _
    from hE, show ({E ∈ endFaces V x 0 |
      ∃ D : endFaces V x 2, Quotient.mk _ D = Quotient.mk _ (poly p₀ b₀) ∧ E ⊆ D.1}.ncard) = _
    from hV, show ({D : endFaces V x 2 |
      Quotient.mk _ D = Quotient.mk _ (poly p₀ b₀)}.ncard) = _ from hF]
  simp only [classEuler, FlagSurface.eulerChar] at hχ hcx
  omega

end LowDimensionalTopology.Tower
