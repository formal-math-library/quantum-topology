/-
Families of curves and framings which redraw the inner ribbons of pieces.
-/
import Canon.Lemmas.DefectTQFT.FRS.Existence.LayoutSplice
import Canon.Lemmas.DefectTQFT.FRS.Existence.SheetPartColumns

/-!
# Drawn pieces

The inner ribbons of a part are drawn by a family of curves with framings: columns below the
fields of bulk insertions, the cores elsewhere, with half twists at the negative germs of boundary
insertions.  An identification of parts of world sheets carries such a family to one of the
carried part, and so a spliced layout gets one from a family of the old layout and families of
its new pieces.

## Main definitions and results

* `DefectTQFT.FRS.LocalPart.IsDrawn`: such families.
* `DefectTQFT.FRS.LocalPart.exists_isDrawn`: they exist with columns and twists.
* `DefectTQFT.FRS.LocalPart.IsDrawn.carry`: they are carried along patches.
* `DefectTQFT.FRS.Layout.Splice.isDrawn_site`: the family of a spliced layout.
-/

open CategoryTheory MonoidalCategory MonObj Set Filter RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X Y : WorldSheet k A}

namespace LocalPart

variable {n : ℕ} {pt : Fin n → X.carrier} {vec : Fin n → EuclideanSpace ℝ (Fin 2)}
  {out : Fin n → Bool} {col : Fin n → C} (L : LocalPart X n pt vec out col)

/-- The curves `f` with the framings `ν` draw the inner ribbons of the part. -/
structure IsDrawn (D : Double X) (Φ : X.Bulk → ℝ × ℝ → X.carrier) (O : X.Bulk → Set (ℝ × ℝ))
    (f : L.Inner → ℝ → X.carrier × ℝ)
    (ν : L.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) : Prop where
  field : ∀ p d, L.kind d = .bulkField p → ∀ q ∈ unitSquare,
    L.plaque d q = Φ p (4 * q.1, 1 + q.2)
  column : ∀ p above r, L.IsVertical p above r →
    L.IsColumnLift D p (Φ p) (O p) above r (f r) (ν r)
  planar : ∀ r, (∀ p above, ¬ L.IsVertical p above r) → f r = fun s => (L.core r s, 0)
  straight : ∀ r, (∀ p above, ¬ L.IsVertical p above r) →
    (∀ b, L.IsLeg b r → IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)) →
      ν r = fun _ => (0, 1)
  twist : ∀ b r, L.IsLeg b r →
    ¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) → L.IsTwistFraming r (ν r)

variable {L}

omit [RightRigidCategory C] in
/-- A ribbon stands over one bulk insertion on one side only. -/
theorem IsVertical.unique {p p' : X.Bulk} {above above' : Bool} {r : L.Inner}
    (h : L.IsVertical p above r) (h' : L.IsVertical p' above' r) : p = p' ∧ above = above' := by
  obtain ⟨d, hd, hget⟩ := h
  obtain ⟨d', hd', hget'⟩ := h'
  obtain rfl := L.legs_unique d d' false _ (List.mem_of_getElem? hget) (List.mem_of_getElem? hget')
  obtain rfl : p = p' := by simpa [hd'] using hd.symm
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hget
  obtain ⟨hlt', he'⟩ := List.getElem?_eq_some_iff.1 hget'
  have := (List.Nodup.getElem_inj_iff (L.legs_nodup d false)).1 (he.trans he'.symm)
  exact ⟨rfl, by cases above <;> cases above' <;> simp_all⟩

omit [RightRigidCategory C] in
/-- A leg of a boundary field is not vertical. -/
theorem IsLeg.not_isVertical {b : X.Bdry} {r : L.Inner} (h : L.IsLeg b r) (p : X.Bulk)
    (above : Bool) : ¬ L.IsVertical p above r := by
  rintro ⟨d', hd', hget'⟩
  obtain ⟨d, hd, hget⟩ := h
  obtain rfl := L.legs_unique d d' false _ (List.mem_of_getElem? hget) (List.mem_of_getElem? hget')
  simp [hd] at hd'

variable (L)

omit [RightRigidCategory C] in
/-- Columns and twists give a drawing. -/
theorem exists_isDrawn {D : Double X} {Φ : X.Bulk → ℝ × ℝ → X.carrier}
    {O : X.Bulk → Set (ℝ × ℝ)}
    (hcols : ∀ p d, L.kind d = .bulkField p → L.HasColumns D p (Φ p) (O p))
    (htw : L.HasTwists) : ∃ f ν, L.IsDrawn D Φ O f ν := by
  classical
  have h : ∀ r, ∃ (f : ℝ → X.carrier × ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) × ℝ),
      (∀ p above, L.IsVertical p above r → L.IsColumnLift D p (Φ p) (O p) above r f ν) ∧
      ((∀ p above, ¬ L.IsVertical p above r) → f = fun s => (L.core r s, 0)) ∧
      ((∀ p above, ¬ L.IsVertical p above r) → (∀ b, L.IsLeg b r →
        IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)) → ν = fun _ => (0, 1)) ∧
      ∀ b, L.IsLeg b r → ¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b) →
        L.IsTwistFraming r ν := fun r => by
    by_cases hv : ∃ p above, L.IsVertical p above r
    · obtain ⟨p, above, hp⟩ := hv
      obtain ⟨d, hd, hget⟩ := id hp
      obtain ⟨f, ν, hfν⟩ := (hcols p d hd).2 above r hp
      refine ⟨f, ν, fun p' above' hp' => ?_, fun hn => absurd hp (hn p above),
        fun hn => absurd hp (hn p above), fun b hb => absurd hp (hb.not_isVertical p above)⟩
      obtain ⟨rfl, rfl⟩ := hp.unique hp'
      exact hfν
    simp only [not_exists] at hv
    by_cases hn : ∃ b, L.IsLeg b r ∧ ¬ IsBoundaryPositive X.orientation (X.bdryPt b) (X.bdryVec b)
    · obtain ⟨b, hb, hneg⟩ := hn
      obtain ⟨ν, hν⟩ := htw b r hb hneg
      exact ⟨_, ν, fun p above hp => absurd hp (hv p above), fun _ => rfl,
        fun _ hpos => absurd (hpos b hb) hneg, fun _ _ _ => hν⟩
    exact ⟨_, _, fun p above hp => absurd hp (hv p above), fun _ => rfl, fun _ _ => rfl,
      fun b hb hneg => absurd ⟨b, hb, hneg⟩ hn⟩
  choose f ν h1 h2 h3 h4 using h
  exact ⟨f, ν, fun p d hd => (hcols p d hd).1 d hd, fun p above r => h1 r p above, h2, h3,
    fun b r => h4 r b⟩

variable {L}

/-- Drawings are carried along patches. -/
theorem IsDrawn.carry {D : Double X} {D' : Double Y} {Φ : X.Bulk → ℝ × ℝ → X.carrier}
    {O : X.Bulk → Set (ℝ × ℝ)} {Φ' : Y.Bulk → ℝ × ℝ → Y.carrier} {O' : Y.Bulk → Set (ℝ × ℝ)}
    {f : L.Inner → ℝ → X.carrier × ℝ} {ν : L.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : L.IsDrawn D Φ O f ν) (P : SheetPatch X Y) (hP : P.Matches D D')
    (hL : L.image ⊆ P.toPart.source)
    (hleg : ∀ b d, L.kind d = .boundaryField b → X.bdryPt b ∈ P.toPart.source)
    (hchart : ∀ p d, L.kind d = .bulkField p → IsFieldChart p (Φ p) (O p) ∧
      MapsTo (Φ p) (O p) P.toPart.source ∧ Φ' (P.bulk p) = P.toPart ∘ Φ p ∧
      O' (P.bulk p) = O p) :
    (L.carry P hL).IsDrawn D' Φ' O' (fun r s => (P.toPart (f r s).1, (f r s).2))
      (fun r s => (P.deriv (f r s).1 (ν r s).1, (ν r s).2)) := by
  have hpl : ∀ r, (∀ p above, ¬ (L.carry P hL).IsVertical p above r) →
      ∀ p above, ¬ L.IsVertical p above r := fun r hr p above hp =>
    hr (P.bulk p) above ((L.isVertical_carry P hL).2 ⟨p, hp, rfl⟩)
  refine ⟨fun p' d hd q hq => ?_, fun p' above r hr => ?_, fun r hr => ?_, fun r hr hpos => ?_,
    fun b' r hr hneg => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := ((L.kind d).carry_eq_bulkField P).1 hd
    rw [(hchart p d hp).2.2.1]
    exact congrArg P.toPart (h.field p d hp q hq)
  · obtain ⟨p, hp, rfl⟩ := (L.isVertical_carry P hL).1 hr
    obtain ⟨d, hd, hget⟩ := id hp
    obtain ⟨hΦ, hO, hΦ', hO'⟩ := hchart p d hd
    rw [hΦ', hO']
    exact (h.column p above r hp).carry P hP hL hΦ hO
  · show (fun s => (P.toPart (f r s).1, (f r s).2)) = _
    rw [h.planar r (hpl r hr)]
    rfl
  · show (fun s => (P.deriv (f r s).1 (ν r s).1, (ν r s).2)) = _
    rw [h.straight r (hpl r hr) fun b hb => by
      obtain ⟨d, hd, hget⟩ := id hb
      exact (P.isBoundaryPositive_bdry_iff ⟨b, hleg b d hd⟩).1
        (hpos _ ((L.isLeg_carry P hL).2 ⟨b, hleg b d hd, hb, rfl⟩))]
    funext s
    rw [map_zero]
  · obtain ⟨b, hbs, hb, rfl⟩ := (L.isLeg_carry P hL).1 hr
    have e := h.planar r (hb.not_isVertical)
    rw [e]
    exact (h.twist b r hb fun hpos =>
      hneg ((P.isBoundaryPositive_bdry_iff ⟨b, hbs⟩).2 hpos)).carry P hL

end LocalPart

namespace Layout.Splice

variable {c : BoundaryCollar X.carrier} {L : Layout c} {P : SheetPatch X Y}
  {c' : BoundaryCollar Y.carrier} (S : Splice L P c')

/-- The curves at all places of the spliced layout: those of the old places through the part. -/
def siteCurve (f : ∀ i, (L.piece i).part.Inner → ℝ → X.carrier × ℝ)
    (f₁ : ∀ n, (S.piece n).part.Inner → ℝ → Y.carrier × ℝ) :
    ∀ i, (S.layout.piece i).part.Inner → ℝ → Y.carrier × ℝ
  | .inl i => fun r s => (P.toPart (f i.1 r s).1, (f i.1 r s).2)
  | .inr n => f₁ n

/-- The framings at all places of the spliced layout. -/
def siteFraming (f : ∀ i, (L.piece i).part.Inner → ℝ → X.carrier × ℝ)
    (ν : ∀ i, (L.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ)
    (ν₁ : ∀ n, (S.piece n).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ) :
    ∀ i, (S.layout.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ
  | .inl i => fun r s => (P.deriv (f i.1 r s).1 (ν i.1 r s).1, (ν i.1 r s).2)
  | .inr n => ν₁ n

/-- A family of the old layout and families of the new pieces draw the spliced layout. -/
theorem isDrawn_site {D : Double X} {D' : Double Y} (hP : P.Matches D D')
    {Φ : X.Bulk → ℝ × ℝ → X.carrier} {O : X.Bulk → Set (ℝ × ℝ)}
    {Φ' : Y.Bulk → ℝ × ℝ → Y.carrier} {O' : Y.Bulk → Set (ℝ × ℝ)}
    (hchart : ∀ p, IsFieldChart p (Φ p) (O p) ∧ MapsTo (Φ p) (O p) P.toPart.source ∧
      Φ' (P.bulk p) = P.toPart ∘ Φ p ∧ O' (P.bulk p) = O p)
    {f : ∀ i, (L.piece i).part.Inner → ℝ → X.carrier × ℝ}
    {ν : ∀ i, (L.piece i).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    {f₁ : ∀ n, (S.piece n).part.Inner → ℝ → Y.carrier × ℝ}
    {ν₁ : ∀ n, (S.piece n).part.Inner → ℝ → EuclideanSpace ℝ (Fin 2) × ℝ}
    (h : ∀ i ∉ S.dropped, (L.piece i).part.IsDrawn D Φ O (f i) (ν i))
    (h₁ : ∀ n, (S.piece n).part.IsDrawn D' Φ' O' (f₁ n) (ν₁ n)) :
    ∀ i, (S.layout.piece i).part.IsDrawn D' Φ' O' (S.siteCurve f f₁ i)
      (S.siteFraming f ν ν₁ i)
  | .inl i => (h i.1 i.2).carry P hP
      ((L.piece i.1).image_subset_source P S.follows (S.region_subset i.1 i.2))
      (fun b d hd => (L.piece i.1).boundaryField_at b d hd ▸ S.point_mem i.2)
      fun p _ _ => hchart p
  | .inr n => h₁ n

end Layout.Splice

end DefectTQFT.FRS

end
