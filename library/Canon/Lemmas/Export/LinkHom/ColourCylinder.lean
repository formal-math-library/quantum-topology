/-
Colour cylinders: their degree, and their uniqueness.
-/
import Canon.Export.LinkHom.TwistedComparison
import Canon.Lemmas.ClarkMorrisonWalker.Components
import Canon.Lemmas.Export.LinkHom.CirclePoints

/-!
# Colour cylinders

A surface of degree zero without dots whose components join circles without marks in pairs, each
component having at most one seam, which parts the two circles, consists of cylinders.  Colour
cylinders are determined up to homeomorphism by the circles that they join and their colours.

## Main results

* `Export.isColourCylinder_of_degree_eq_zero`, `Export.IsColourCylinder.degree_eq_zero`
* `Export.IsColourCylinder.isHomeomorphic`
* `Export.bijective_over`
-/

namespace Export

open BarNatan ClarkMorrisonWalker Sum

variable {S T : DisorientedSmoothing} {A B : Type} {Y Y' : DisorientedSurface S T}

/-- A region that meets no seam is alone in its component. -/
theorem eq_of_compOf_eq {r s : Y.Region} (hz : ∀ z b, r ≠ Y.regionOf (inr (inr (z, b))))
    (hs : Y.compOf s = Y.compOf r) : s = r := by
  have h' : ∀ u v, Relation.EqvGen Y.Adjacent u v → (u = r ↔ v = r) := by
    intro u v huv
    induction huv with
    | rel u v h =>
      obtain ⟨z, rfl, rfl⟩ := h
      exact ⟨fun e => absurd e.symm (hz z true), fun e => absurd e.symm (hz z false)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (h' s r (Quot.eqvGen_exact hs)).2 rfl

section

variable {alt : A → BoundaryPiece S T Y.Seam} {res : B → BoundaryPiece S T Y.Seam} {over : B → A}
  {c : B → Bool}

/-- The two circles of a cylinder coloured `false` are on one region. -/
theorem regionOf_eq_of_eq_false (hover : Function.Injective over)
    (hbij : Function.Bijective fun l => Y.compOf (Y.regionOf (alt l)))
    (hcomp : ∀ C, Y.compOf (Y.regionOf (res C)) = Y.compOf (Y.regionOf (alt (over C))))
    {e : Y.Seam ≃ {C : B // c C = true}}
    (he : ∀ z, Y.regionOf (inr (inr (z, true))) = Y.regionOf (alt (over (e z).1)) ∧
      Y.regionOf (inr (inr (z, false))) = Y.regionOf (res (e z).1)) {C : B} (hC : c C = false) :
    Y.regionOf (res C) = Y.regionOf (alt (over C)) := by
  refine eq_of_compOf_eq (fun z b hz => ?_) (hcomp C)
  have h1 : Y.compOf (Y.regionOf (alt (over (e z).1))) = Y.compOf (Y.regionOf (alt (over C))) := by
    rw [hz]
    cases b
    · rw [(he z).2, hcomp]
    · rw [(he z).1]
  exact Bool.false_ne_true (hC.symm.trans (hover (hbij.1 h1) ▸ (e z).2))

/-- **A colour cylinder by its degree**: of the surface only the total Euler characteristic is
needed, the regions then being annuli. -/
theorem isColourCylinder_of_degree_eq_zero [IsEmpty (EndMark S T)]
    (hover : Function.Bijective over) (hne : ∀ a C, alt a ≠ res C)
    (halt : ∀ a z, alt a ≠ inr (inr z)) (hres : ∀ C z, res C ≠ inr (inr z))
    (hdots : ∀ r, Y.dots r = 0) (hdeg : Y.degree = 0)
    (hbij : Function.Bijective fun l => Y.compOf (Y.regionOf (alt l)))
    (hcomp : ∀ C, Y.compOf (Y.regionOf (res C)) = Y.compOf (Y.regionOf (alt (over C))))
    (hseam : ∃ e : Y.Seam ≃ {C : B // c C = true}, ∀ z,
      Y.regionOf (inr (inr (z, true))) = Y.regionOf (alt (over (e z).1)) ∧
        Y.regionOf (inr (inr (z, false))) = Y.regionOf (res (e z).1)) :
    IsColourCylinder Y alt res over c := by
  refine ⟨fun r => ⟨hdots r, ?_⟩, hbij, hcomp, hseam⟩
  obtain ⟨e, he⟩ := hseam
  have hflat := fun C hC => regionOf_eq_of_eq_false hover.1 hbij hcomp he (C := C) hC
  have hseam : ∀ C, c C = true → ∃ z, Y.regionOf (inr (inr (z, true))) = Y.regionOf (alt (over C)) ∧
      Y.regionOf (inr (inr (z, false))) = Y.regionOf (res C) := fun C hC => by
    have := he (e.symm ⟨C, hC⟩)
    rw [Equiv.apply_symm_apply] at this
    exact ⟨_, this⟩
  -- two pieces of boundary on the region of each circle
  have htwo : ∀ C, (∃ p q, p ≠ q ∧ Y.regionOf p = Y.regionOf (alt (over C)) ∧
      Y.regionOf q = Y.regionOf (alt (over C))) ∧
      ∃ p q, p ≠ q ∧ Y.regionOf p = Y.regionOf (res C) ∧ Y.regionOf q = Y.regionOf (res C) := by
    intro C
    cases hC : c C
    · exact ⟨⟨_, _, hne _ _, rfl, hflat C hC⟩, _, _, hne _ _, (hflat C hC).symm, rfl⟩
    · obtain ⟨z, h1, h2⟩ := hseam C hC
      exact ⟨⟨_, _, halt _ _, rfl, h1⟩, _, _, hres _ _, rfl, h2⟩
  have hcircle : ∀ r, ∃ C, r = Y.regionOf (alt (over C)) ∨ r = Y.regionOf (res C) := by
    intro r
    by_contra! H
    obtain ⟨a, ha⟩ := hbij.2 (Y.compOf r)
    obtain ⟨C, rfl⟩ := hover.2 a
    refine (H C).1 (eq_of_compOf_eq (fun z b hr => ?_) ha).symm
    cases b
    · exact (H _).2 (hr.trans (he z).2)
    · exact (H _).1 (hr.trans (he z).1)
  have hcard : ∀ r, 2 ≤ Nat.card (Y.BoundaryCurve r) := by
    intro r
    rw [DisorientedSurface.natCard_boundaryCurve_of_isEmpty]
    obtain ⟨p, q, hpq, hp, hq⟩ : ∃ p q, p ≠ q ∧ Y.regionOf p = r ∧ Y.regionOf q = r := by
      obtain ⟨C, rfl | rfl⟩ := hcircle r
      exacts [(htwo C).1, (htwo C).2]
    exact Finite.one_lt_card_iff_nontrivial.2
      ⟨⟨p, hp⟩, ⟨q, hq⟩, fun e => hpq (congrArg Subtype.val e)⟩
  have hgenus : ∀ r, ∃ g : ℕ, Y.euler r = 2 - 2 * (g : ℤ) - Nat.card (Y.BoundaryCurve r) :=
    Y.exists_genus
  have hle : ∀ r, Y.euler r ≤ 0 := fun r => by
    obtain ⟨g, hg⟩ := hgenus r
    have := hcard r
    omega
  have hsum : ∑ᶠ r, Y.euler r = 0 := by
    simpa [DisorientedSurface.degree, DisorientedSurface.eulerChar, hdots] using hdeg
  have := Fintype.ofFinite Y.Region
  rw [finsum_eq_sum_of_fintype, Finset.sum_eq_zero_iff_of_nonpos fun r _ => hle r] at hsum
  obtain ⟨g, hg⟩ := hgenus r
  have h1 := hcard r
  have h2 := hsum r (Finset.mem_univ r)
  exact ⟨h2, by omega⟩

/-- Colour cylinders between circles without marks have degree zero. -/
theorem IsColourCylinder.degree_eq_zero [IsEmpty (EndMark S T)]
    (h : IsColourCylinder Y alt res over c) : Y.degree = 0 := by
  simp [DisorientedSurface.degree, DisorientedSurface.eulerChar, h.1]

/-- The two circles of a cylinder are on one region exactly if it has no seam. -/
theorem IsColourCylinder.regionOf_eq_iff [IsEmpty (EndMark S T)]
    (h : IsColourCylinder Y alt res over c) (hover : Function.Injective over)
    (hne : ∀ a C, alt a ≠ res C) (halt : ∀ a z, alt a ≠ inr (inr z))
    (hres : ∀ C z, res C ≠ inr (inr z)) (C : B) :
    Y.regionOf (res C) = Y.regionOf (alt (over C)) ↔ c C = false := by
  obtain ⟨hann, hbij, hcomp, e, he⟩ := h
  refine ⟨fun hr => ?_, regionOf_eq_of_eq_false hover hbij hcomp he⟩
  by_contra hC
  have h2 := (hann (Y.regionOf (alt (over C)))).2.2
  rw [DisorientedSurface.natCard_boundaryCurve_of_isEmpty, Nat.card_eq_two_iff] at h2
  obtain ⟨x, y, -, hxy⟩ := h2
  have hz := he (e.symm ⟨C, Bool.eq_true_of_not_eq_false hC⟩)
  rw [Equiv.apply_symm_apply] at hz
  have key : ∀ p, Y.regionOf p = Y.regionOf (alt (over C)) → p = x.1 ∨ p = y.1 := fun p hp => by
    have : (⟨p, hp⟩ : {p // Y.regionOf p = _}) ∈ ({x, y} : Set _) := hxy ▸ Set.mem_univ _
    exact this.imp (congrArg Subtype.val) (congrArg Subtype.val)
  have h1 := key _ rfl
  have h2 := key _ hr
  have h3 := key _ hz.1
  have n1 := hne (over C) C
  have n2 := halt (over C) (e.symm ⟨C, Bool.eq_true_of_not_eq_false hC⟩, true)
  have n3 := hres C (e.symm ⟨C, Bool.eq_true_of_not_eq_false hC⟩, true)
  grind

end

variable {alt : A → S.Circle ⊕ T.Circle} {res : B → S.Circle ⊕ T.Circle} {over : B → A}
  {c : B → Bool}

/-- The region at the end `alt` of the cylinder over `C`, and at its other end. -/
def endRegion (Y : DisorientedSurface S T) (alt : A → S.Circle ⊕ T.Circle)
    (res : B → S.Circle ⊕ T.Circle) (over : B → A) (x : B × Bool) : Y.Region :=
  Y.regionOf (Sum.map id inl (bif x.2 then alt (over x.1) else res x.1))

/-- The regions of a colour cylinder are those at its ends, and the colour tells which agree. -/
theorem IsColourCylinder.endRegion [IsEmpty (EndMark S T)]
    (h : IsColourCylinder Y (fun a => Sum.map id inl (alt a)) (fun C => Sum.map id inl (res C))
      over c) (hover : Function.Bijective over) (hne : ∀ a C, alt a ≠ res C)
    (hsurj : ∀ p, (∃ a, alt a = p) ∨ ∃ C, res C = p) :
    Function.Surjective (endRegion Y alt res over) ∧ ∀ x y,
      endRegion Y alt res over x = endRegion Y alt res over y ↔
        x.1 = y.1 ∧ (x.2 = y.2 ∨ c x.1 = false) := by
  have hinj :
      Function.Injective (Sum.map id inl : S.Circle ⊕ T.Circle → BoundaryPiece S T Y.Seam) :=
    Sum.map_injective.2 ⟨Function.injective_id, inl_injective⟩
  have hpiece : ∀ (p : S.Circle ⊕ T.Circle) (z : Y.Seam × Bool),
      (Sum.map id inl p : BoundaryPiece S T Y.Seam) ≠ inr (inr z) := by
    rintro (p | p) z <;> simp
  have hiff := h.regionOf_eq_iff hover.1 (fun a C e => hne a C (hinj e)) (fun a => hpiece _)
    (fun C => hpiece _)
  obtain ⟨hann, hbij, hcomp, e, he⟩ := h
  refine ⟨fun r => ?_, fun x y => ?_⟩
  · have h2 := (hann r).2.2
    rw [DisorientedSurface.natCard_boundaryCurve_of_isEmpty] at h2
    obtain ⟨⟨p, rfl⟩⟩ : Nonempty {p // Y.regionOf p = r} := (Nat.card_pos_iff.1 (h2 ▸ two_pos)).1
    have hends : ∀ q : S.Circle ⊕ T.Circle, ∃ x, Export.endRegion Y alt res over x =
        Y.regionOf (Sum.map id inl q) := by
      intro q
      obtain ⟨a, rfl⟩ | ⟨C, rfl⟩ := hsurj q
      · obtain ⟨C, rfl⟩ := hover.2 a
        exact ⟨(C, true), rfl⟩
      · exact ⟨(C, false), rfl⟩
    rcases p with p | p | ⟨z, b⟩
    · exact hends (inl p)
    · exact hends (inr p)
    · cases b
      · exact ⟨((e z).1, false), (he z).2.symm⟩
      · exact ⟨((e z).1, true), (he z).1.symm⟩
  · have hc : ∀ x, Y.compOf (Export.endRegion Y alt res over x) =
        Y.compOf (Y.regionOf (Sum.map id inl (alt (over x.1)))) := by
      rintro ⟨C, b⟩
      cases b
      exacts [hcomp C, rfl]
    constructor
    · intro hxy
      have h1 : x.1 = y.1 := hover.1 (hbij.1 ((hc x).symm.trans ((congrArg _ hxy).trans (hc y))))
      refine ⟨h1, or_iff_not_imp_left.2 fun h2 => ?_⟩
      obtain ⟨C, b⟩ := x
      obtain ⟨C', b'⟩ := y
      obtain rfl : C = C' := h1
      refine (hiff C).1 ?_
      cases b <;> cases b'
      exacts [absurd rfl h2, hxy, hxy.symm, absurd rfl h2]
    · obtain ⟨C, b⟩ := x
      obtain ⟨C', b'⟩ := y
      rintro ⟨rfl : C = C', rfl | hC⟩
      · rfl
      · have := (hiff C).2 hC
        cases b <;> cases b'
        exacts [rfl, this, this.symm, rfl]

/-- **A colour cylinder is determined**, up to homeomorphism, by the circles that it joins and
their colours. -/
theorem IsColourCylinder.isHomeomorphic [IsEmpty (EndMark S T)]
    (h : IsColourCylinder Y (fun a => Sum.map id inl (alt a)) (fun C => Sum.map id inl (res C))
      over c)
    (h' : IsColourCylinder Y' (fun a => Sum.map id inl (alt a)) (fun C => Sum.map id inl (res C))
      over c) (hover : Function.Bijective over) (hne : ∀ a C, alt a ≠ res C)
    (hsurj : ∀ p, (∃ a, alt a = p) ∨ ∃ C, res C = p) : Y.IsHomeomorphic Y' := by
  obtain ⟨hs, hi⟩ := h.endRegion hover hne hsurj
  obtain ⟨hs', hi'⟩ := h'.endRegion hover hne hsurj
  obtain ⟨hann, -, -, e, he⟩ := h
  obtain ⟨hann', -, -, e', he'⟩ := h'
  have hker : ∀ x y, Export.endRegion Y alt res over x = Export.endRegion Y alt res over y ↔
      Export.endRegion Y' alt res over x = Export.endRegion Y' alt res over y := fun x y =>
    (hi x y).trans (hi' x y).symm
  let g : Y.Region → Y'.Region := fun r => Export.endRegion Y' alt res over (hs r).choose
  have hg : ∀ x, g (Export.endRegion Y alt res over x) = Export.endRegion Y' alt res over x :=
    fun x => (hker _ _).1 (hs (Export.endRegion Y alt res over x)).choose_spec
  have hgb : Function.Bijective g := by
    refine ⟨fun r r' hr => ?_, fun r => ?_⟩
    · obtain ⟨x, rfl⟩ := hs r
      obtain ⟨y, rfl⟩ := hs r'
      rw [hg, hg] at hr
      exact (hker x y).2 hr
    · obtain ⟨x, rfl⟩ := hs' r
      exact ⟨_, hg x⟩
  have hends : ∀ q : S.Circle ⊕ T.Circle,
      g (Y.regionOf (Sum.map id inl q)) = Y'.regionOf (Sum.map id inl q) := by
    intro q
    obtain ⟨a, rfl⟩ | ⟨C, rfl⟩ := hsurj q
    · obtain ⟨C, rfl⟩ := hover.2 a
      exact hg (C, true)
    · exact hg (C, false)
  refine ⟨e.trans e'.symm, Equiv.ofBijective g hgb, fun m => isEmptyElim m, ?_,
    fun r => (hann' _).2.1.trans (hann r).2.1.symm, fun r => (hann' _).1.trans (hann r).1.symm⟩
  have hee : ∀ z, e' (e'.symm (e z)) = e z := fun z => e'.apply_symm_apply _
  rintro (p | p | ⟨z, b⟩)
  · exact hends (inl p)
  · exact hends (inr p)
  · have h2 := he' (e'.symm (e z))
    rw [hee] at h2
    cases b
    · exact ((congrArg g (he z).2).trans (hg ((e z).1, false))).trans h2.2.symm
    · exact ((congrArg g (he z).1).trans (hg ((e z).1, true))).trans h2.1.symm

/-- The circles of the oriented resolution are those of the smoothing, through the same points. -/
theorem bijective_over {X : OrientedTangleDiagram []}
    {over : (X.toCode.1.disorientedSmoothing X.toCode.2
        (X.toCode.1.orientedState X.toCode.2)).Circle →
      (X.smoothing (X.toCode.1.orientedState X.toCode.2)).Loop}
    (h : ∀ p C, X.toCode.1.LiesOnPiece X.toCode.2 _ p (inl C) → loopThrough X _ p = over C) :
    Function.Bijective over := by
  refine ⟨fun C C' e => ?_, fun l => ?_⟩
  · have hC := Diagram.PD.liesOn_pieceRep (D := X.toCode.1) (o := X.toCode.2)
      (s := X.toCode.1.orientedState X.toCode.2) (inl C)
    have hC' := Diagram.PD.liesOn_pieceRep (D := X.toCode.1) (o := X.toCode.2)
      (s := X.toCode.1.orientedState X.toCode.2) (inl C')
    exact Subtype.ext (hC.symm.trans ((circle_eq_of_loopThrough_eq ((h _ _ hC).trans
      (e.trans (h _ _ hC').symm))).trans hC'))
  · obtain ⟨p, rfl⟩ := loopThrough_surjective _ l
    let C : (X.toCode.1.disorientedSmoothing X.toCode.2
        (X.toCode.1.orientedState X.toCode.2)).Circle :=
      ⟨Sum.elim (X.toCode.1.dartCircle _) (X.toCode.1.loopCircle _) p, fun _ hd => (hd rfl).elim⟩
    exact ⟨C, (h p C (by rcases p with d | l <;> rfl)).symm⟩

end Export
