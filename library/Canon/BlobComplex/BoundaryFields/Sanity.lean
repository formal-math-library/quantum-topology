import Canon.BlobComplex.BoundaryFields
import Canon.BlobComplex.LowerPart.Sanity
import Canon.Lemmas.ChainFactorization.Blob.MapModel
import Canon.Lemmas.ChainFactorization.Gluing.IntervalCollar
import Canon.Lemmas.ChainFactorization.Gluing.Rests
import Canon.Models.ChainFactorization.Gluing.Prism

/-!
# Tests for boundary values of cylinders and marked pieces

In the fields of maps to a space:

* the boundary value of a labelled cylinder is `a` on the lower end, `b` on the upper one and `d`
  on every height of the side, that of a marked piece `c` on the rest, `a` at the level and `d`
  on the side; both are determined by their parts and kept by homeomorphisms of intervals;
* for two intervals glued to `[0, 2]` a boundary value splits exactly into its values at the ends;
* between different values at the ends of an interval there is no field;
* for two squares glued along a side a boundary value may split along the two ends of that side.
-/

noncomputable section

namespace BlobComplex.BoundaryFieldsSanity

open Set

open MapModel ManifoldSanity SystemOfFields ChainFactorization.IntervalCollar

section Maps

variable (n : ℕ) (T : Type) [TopologicalSpace T]

/-- On the lower end the boundary value of a cylinder is `a`, on the upper end `b`. -/
theorem cylinderField_ends (Y : Manifold n) (d : (maps (n + 1) T).BoundaryValue Y) {s t : ℝ}
    (h : s < t) (a b : (maps (n + 1) T).EndField Y d) (y : Y) :
    ((maps (n + 1) T).cylinderField Y d h a b).1
        (Y.endIncl h ⟨s, left_mem_Icc.2 h.le⟩ (Or.inl rfl) y) = a.1.1 y ∧
      ((maps (n + 1) T).cylinderField Y d h a b).1
        (Y.endIncl h ⟨t, right_mem_Icc.2 h.le⟩ (Or.inr rfl) y) = b.1.1 y := by
  obtain ⟨g, hg, hw⟩ := (maps (n + 1) T).assembles_cylinderField Y d h a b
  have key := (glueAlong_eq_some g _ _).1 hw
  exact ⟨(congrArg _ (hg _).symm).trans (key (Sum.inl (Sum.inl y))),
    (congrArg _ (hg _).symm).trans (key (Sum.inl (Sum.inr y)))⟩

/-- On the side the boundary value of a cylinder is `d` at every height. -/
theorem cylinderField_side (Y : Manifold (n + 1)) (d : (maps (n + 2) T).BoundaryValue Y)
    {s t : ℝ} (h : s < t) (a b : (maps (n + 2) T).EndField Y d) (y : Y.boundary) (u : Icc s t) :
    ((maps (n + 2) T).cylinderField Y d h a b).1 (Y.sideIncl h (y, u)) =
      (d : (maps (n + 2) T).Field Y.boundary).1 y := by
  obtain ⟨g, hg, hw⟩ := (maps (n + 2) T).assembles_cylinderField Y d h a b
  exact (congrArg _ (hg _).symm).trans ((glueAlong_eq_some g _ _).1 hw (Sum.inr (y, u)))

/-- The boundary value of a marked piece is `c` on the rest and `a` at the level. -/
theorem lowerField_parts {M M' : Manifold (n + 1)} {Y : Manifold n} {p : BoundaryPart M Y}
    {p' : BoundaryPart M' Y} (X : CollaredGluing p p')
    {d : (maps (n + 1) T).BoundaryValue Y} {c : (maps (n + 1) T).Field p.rest}
    (hc : p.Restricts d c) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (a : (maps (n + 1) T).EndField Y d) :
    (∀ z (r : p.rest), z.1 = X.leftIncl h0 h1 (p.restIncl r).1 →
      ((maps (n + 1) T).lowerField X hc h0 h1 a).1 z = c.1 r) ∧
    ∀ z (y : Y), z.1 = X.collarIncl h0 h1 (y, ⟨t, h0.le, le_rfl⟩) →
      ((maps (n + 1) T).lowerField X hc h0 h1 a).1 z = a.1.1 y := by
  obtain ⟨g, hg, hw⟩ := (maps (n + 1) T).assembles_lowerField X hc h0 h1 a
  have key := (glueAlong_eq_some g _ _).1 hw
  refine ⟨fun z r hz => ?_, fun z y hz => ?_⟩
  · exact (congrArg _ ((Subtype.ext hz).trans (hg _).symm)).trans (key (Sum.inl (Sum.inl r)))
  · exact (congrArg _ ((Subtype.ext hz).trans (hg _).symm)).trans (key (Sum.inl (Sum.inr y)))

/-- On the side the boundary value of a marked piece is `d` at every height. -/
theorem lowerField_side {M M' : Manifold (n + 2)} {Y : Manifold (n + 1)} {p : BoundaryPart M Y}
    {p' : BoundaryPart M' Y} (X : CollaredGluing p p')
    {d : (maps (n + 2) T).BoundaryValue Y} {c : (maps (n + 2) T).Field p.rest}
    (hc : p.Restricts d c) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (a : (maps (n + 2) T).EndField Y d)
    (z : (X.lower h0 h1).boundary) (y : Y.boundary) (u : Icc 0 t)
    (hz : z.1 = X.collarIncl h0 h1 (y.1, u)) :
    ((maps (n + 2) T).lowerField X hc h0 h1 a).1 z =
      (d : (maps (n + 2) T).Field Y.boundary).1 y := by
  obtain ⟨g, hg, hw⟩ := (maps (n + 2) T).assembles_lowerField X hc h0 h1 a
  exact (congrArg _ ((Subtype.ext hz).trans (hg _).symm)).trans
    ((glueAlong_eq_some g _ _).1 hw (Sum.inr (y, u)))

/-- The parts of a splitting are determined by the glued manifold and its boundary value. -/
theorem splits_unique {M M' : Manifold (n + 1)} {Y : Manifold n} {p : BoundaryPart M Y}
    {p' : BoundaryPart M' Y} (W : p.GluedAlong p') (c : (maps (n + 1) T).Field W.total.boundary)
    (cM cN : (maps (n + 1) T).Field p.rest) (cM' cN' : (maps (n + 1) T).Field p'.rest)
    (h₁ : BoundaryPart.Splits W c cM cM') (h₂ : BoundaryPart.Splits W c cN cN') :
    cM = cN ∧ cM' = cN' := by
  obtain ⟨g, hg, hw⟩ := h₁
  obtain ⟨g', hg', hw'⟩ := h₂
  have key : ∀ r, ((maps (n + 1) T).sumEquiv _ _ (cM, cM')).1 r =
      ((maps (n + 1) T).sumEquiv _ _ (cN, cN')).1 r := fun r =>
    (((glueAlong_eq_some g _ _).1 hw r).symm.trans
      (congrArg c.1 (Subtype.ext ((hg r).trans (hg' r).symm)))).trans
      ((glueAlong_eq_some g' _ _).1 hw' r)
  exact ⟨MapField.ext fun r => key (Sum.inl r), MapField.ext fun r => key (Sum.inr r)⟩

end Maps

/-- The boundary value of a labelled cylinder is determined by its parts. -/
theorem cylinderField_unique {n : ℕ} {S : SystemOfFields (n + 1)} (Y : Manifold n)
    (d : S.BoundaryValue Y) {s t : ℝ} (h : s < t) (a b : S.EndField Y d)
    (e : S.Field (Y.cylinder h).boundary)
    (he : S.Assembles (Y.cylinderParts h)
      (S.sumEquiv _ _ (S.sumEquiv Y Y (a.1, b.1), S.sideField Y n.le_succ d h)) e) :
    e = S.cylinderField Y d h a b :=
  he.unique (S.assembles_cylinderField Y d h a b)

/-- An order preserving homeomorphism of intervals carries the boundary value of one labelled
cylinder to that of the other. -/
theorem cylinderField_reparam {n : ℕ} {S : SystemOfFields (n + 1)} (Y : Manifold n)
    (d : S.BoundaryValue Y) {s t s' t' : ℝ} (h : s < t) (h' : s' < t')
    (e : Icc s t ≃ₜ Icc s' t') (hs : (e ⟨s, left_mem_Icc.2 h.le⟩ : ℝ) = s')
    (ht : (e ⟨t, right_mem_Icc.2 h.le⟩ : ℝ) = t') (a b : S.EndField Y d) :
    S.map (Manifold.boundaryMap
        ((Homeomorph.refl Y).prodCongr e : Y.cylinder h ≃ₜ Y.cylinder h'))
      (S.cylinderField Y d h a b) = S.cylinderField Y d h' a b := by
  let φ : Y.cylinder h ≃ₜ Y.cylinder h' := (Homeomorph.refl Y).prodCongr e
  let σ : Y.side h' ≃ₜ Y.side h := (Homeomorph.refl ↥Y.rim).prodCongr e.symm
  have h₁ := SystemOfFields.Assembles.homeo (S := S)
    (Manifold.sumMap (Homeomorph.refl (Y.sum Y)) σ)
    (S.sumEquiv _ _ (S.sumEquiv Y Y (a.1, b.1), S.sideField Y n.le_succ d h'))
  rw [show S.map (Manifold.sumMap (Homeomorph.refl (Y.sum Y)) σ) _ =
      S.sumEquiv _ _ (S.sumEquiv Y Y (a.1, b.1), S.sideField Y n.le_succ d h) from
    (S.map_sumEquiv _ _ _ _).trans (congrArg _ (Prod.ext (S.map_refl _ _)
      (S.map_sideField Y n.le_succ d h' h σ fun _ => rfl)))] at h₁
  refine S.eq_cylinderField (((h₁.comp (S.assembles_cylinderField Y d h a b)).comp_homeo
    (Manifold.boundaryMap φ)).congr_map fun q => Subtype.ext ?_)
  rcases q with (q | q) | q <;> refine Prod.ext rfl (Subtype.ext ?_)
  · exact hs
  · exact ht
  · exact congrArg Subtype.val (e.apply_symm_apply q.2)

/-- The boundary value of a marked piece is determined by its parts. -/
theorem eq_lowerField {n : ℕ} {S : SystemOfFields (n + 1)} {M M' : Manifold (n + 1)}
    {Y : Manifold n} {p : BoundaryPart M Y} {p' : BoundaryPart M' Y} (X : CollaredGluing p p')
    {d : S.BoundaryValue Y} {c : S.Field p.rest} (hc : p.Restricts d c) {t : ℝ} (h0 : 0 < t)
    (h1 : t < 1) (a : S.EndField Y d) (e : S.Field (X.lower h0 h1).boundary)
    (he : S.Assembles (X.lowerParts h0 h1)
      (S.sumEquiv _ _ (S.sumEquiv p.rest Y (c, a.1), S.sideField Y n.le_succ d h0)) e) :
    e = S.lowerField X hc h0 h1 a :=
  he.unique (S.assembles_lowerField X hc h0 h1 a)

/-- Maps to two points. -/
abbrev S : SystemOfFields 1 := maps 1 Bool

/-- The point carrying the value `b`. -/
def label (b : Bool) : S.EndField point PUnit.unit :=
  ⟨⟨⟨fun _ => b, continuous_const⟩, Nat.zero_le 1⟩, trivial⟩

/-- A field on the point as boundary value at an end. -/
def value (b : Bool) : S.Field endPart.rest :=
  ⟨⟨fun _ => b, continuous_const⟩, Nat.zero_le 1⟩

/-- The two ends of `[0, 2]`. -/
theorem boundary_doubled (x : Icc (0 : ℝ) 2) :
    (x : glued.total) ∈ glued.total.boundarySet ↔ (x : ℝ) = 0 ∨ (x : ℝ) = 2 :=
  Set.ext_iff.1 (Manifold.boundary_Icc two_pos) x

/-- Two intervals glued to `[0, 2]`: the boundary value splits exactly into its values at `0`
and at `2`. -/
theorem splits_iff (c : S.Field glued.total.boundary) (a b : Bool) :
    BoundaryPart.Splits glued c (value a) (value b) ↔
      ∀ z, ((Subtype.val (p := fun y : ℝ => y ∈ Icc (0 : ℝ) 2) z.1 = 0 → c.1 z = a) ∧
        (Subtype.val (p := fun y : ℝ => y ∈ Icc (0 : ℝ) 2) z.1 = 2 → c.1 z = b)) := by
  constructor
  · rintro ⟨g, hg, hw⟩ z
    have key := (glueAlong_eq_some g _ _).1 hw
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · have e : g.proj (Sum.inl PUnit.unit) = z :=
        Subtype.ext ((hg _).trans (Subtype.ext hz.symm))
      exact e ▸ key (Sum.inl PUnit.unit)
    · have e : g.proj (Sum.inr PUnit.unit) = z :=
        Subtype.ext ((hg _).trans (Subtype.ext ((sub_zero 2).trans hz.symm)))
      exact e ▸ key (Sum.inr PUnit.unit)
  · intro hc
    let z₀ : glued.total.boundary :=
      ⟨(⟨0, le_rfl, two_pos.le⟩ : Icc (0 : ℝ) 2), (boundary_doubled _).2 (Or.inl rfl)⟩
    let z₂ : glued.total.boundary :=
      ⟨(⟨2, two_pos.le, le_rfl⟩ : Icc (0 : ℝ) 2), (boundary_doubled _).2 (Or.inr rfl)⟩
    let e : endPart.rest.sum endPart.rest ≃ₜ glued.total.boundary :=
      Manifold.homeoOfBijective (Sum.elim (fun _ => z₀) fun _ => z₂)
        (continuous_sumElim.2 ⟨continuous_const, continuous_const⟩) ⟨by
          have h : ((⟨0, le_rfl, two_pos.le⟩ : Icc (0 : ℝ) 2) : glued.total) ≠
              (⟨2, two_pos.le, le_rfl⟩ : Icc (0 : ℝ) 2) := fun h =>
            two_ne_zero (congrArg Subtype.val h).symm
          rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩) he
          exacts [rfl, (h (congrArg Subtype.val he)).elim,
            (h (congrArg Subtype.val he).symm).elim, rfl], by
          rintro ⟨x, hx⟩
          rcases (boundary_doubled x).1 hx with h | h
          exacts [⟨Sum.inl PUnit.unit, Subtype.ext (Subtype.ext h.symm)⟩,
            ⟨Sum.inr PUnit.unit, Subtype.ext (Subtype.ext h.symm)⟩]⟩
    refine ⟨.homeo e, fun r => ?_, (glueAlong_eq_some _ _ _).2 fun r => ?_⟩
    · rcases r with ⟨⟩ | ⟨⟩
      exacts [Subtype.ext rfl, Subtype.ext (sub_zero 2).symm]
    · rcases r with ⟨⟩ | ⟨⟩
      exacts [(hc z₀).1 rfl, (hc z₂).2 rfl]

/-- With the values exchanged it does not split. -/
theorem not_splits_exchanged :
    ¬ ∀ (c : (maps 1 Bool).Field glued.total.boundary) (a b : (maps 1 Bool).Field endPart.rest),
      BoundaryPart.Splits glued c a b → BoundaryPart.Splits glued c b a := by
  classical
  intro h
  have hd : DiscreteTopology glued.total.boundary :=
    glued.total.boundary.isTopologicalManifold.discreteTopology
  let c : S.Field glued.total.boundary :=
    ⟨⟨fun z => decide (Subtype.val (p := fun y : ℝ => y ∈ Icc (0 : ℝ) 2) z.1 = 0),
      continuous_of_discreteTopology⟩, Nat.zero_le 1⟩
  have hs := h c (value true) (value false) ((splits_iff c true false).2 fun z =>
    ⟨fun hz => decide_eq_true hz, fun hz => decide_eq_false fun h0 => two_ne_zero (hz.symm.trans h0)⟩)
  have := ((splits_iff c false true).1 hs
    ⟨(⟨0, le_rfl, two_pos.le⟩ : Icc (0 : ℝ) 2), (boundary_doubled _).2 (Or.inl rfl)⟩).1 rfl
  exact absurd (this.symm.trans (decide_eq_true rfl)) Bool.false_ne_true

/-- Between different labels no field lives on a cylinder. -/
theorem bd_ne_cylinderField {s t : ℝ} (h : s < t) {a b : Bool} (hab : a ≠ b)
    (x : S.Field (point.cylinder h)) :
    S.bd x ≠ S.cylinderField point PUnit.unit h (label a) (label b) := by
  intro hx
  obtain ⟨h₁, h₂⟩ := cylinderField_ends 0 Bool point PUnit.unit h (label a) (label b) PUnit.unit
  rw [← hx] at h₁ h₂
  have : PreconnectedSpace (point.cylinder h) :=
    have := Subtype.preconnectedSpace (isPreconnected_Icc (a := s) (b := t))
    inferInstanceAs (PreconnectedSpace (PUnit × Icc s t))
  exact hab (h₁.symm.trans ((PreconnectedSpace.constant this x.1.continuous).trans h₂))

/-- No field lives on `[0, 1] ∪ [1, 1 + t]` between different values at its ends. -/
theorem bd_ne_lowerField {t : ℝ} (h0 : 0 < t) (h1 : t < 1) {c a : Bool} (hca : c ≠ a)
    (hc : endPart.Restricts (PUnit.unit : S.BoundaryValue point) (value c))
    (x : S.Field (collared.lower h0 h1)) :
    S.bd x ≠ S.lowerField collared hc h0 h1 (label a) := by
  intro hx
  obtain ⟨hl, hr⟩ := lowerField_parts 0 Bool collared hc h0 h1 (label a)
  have hL := hl ⟨_, (collared.mem_boundarySet_lower h0 h1 _).2 (Or.inl ⟨PUnit.unit, rfl⟩)⟩
    PUnit.unit rfl
  have hR := hr ⟨_, (collared.mem_boundarySet_lower h0 h1 _).2
    (Or.inr ⟨_, Or.inr rfl, rfl⟩)⟩ PUnit.unit rfl
  rw [← hx] at hL hR
  have : PreconnectedSpace (collared.lower h0 h1) := by
    have : PreconnectedSpace interval :=
      show PreconnectedSpace unitInterval from Subtype.preconnectedSpace isPreconnected_Icc
    have := Subtype.preconnectedSpace (isPreconnected_Icc (a := (0 : ℝ)) (b := t))
    have : PreconnectedSpace (point.cylinder h0) :=
      inferInstanceAs (PreconnectedSpace (PUnit × Icc (0 : ℝ) t))
    have h := IsPreconnected.union' (s := range (collared.leftIncl h0 h1))
      (t := range (collared.collarIncl h0 h1)) ⟨collared.leftIncl h0 h1 (1 : unitInterval), ⟨_, rfl⟩,
        ⟨(PUnit.unit, ⟨0, le_rfl, h0.le⟩),
          ((collared.leftIncl_eq_collarIncl_iff h0 h1 _ _).2 ⟨rfl, rfl⟩).symm⟩⟩
      (isPreconnected_range (collared.leftIncl h0 h1).continuous)
      (isPreconnected_range (collared.collarIncl h0 h1).continuous)
    rw [show range (collared.leftIncl h0 h1) ∪ range (collared.collarIncl h0 h1) = univ from
      eq_univ_of_forall fun y => by
        obtain ⟨m, hm⟩ | ⟨q, hq, hqy⟩ := y.2
        · exact Or.inl ⟨m, Subtype.ext hm⟩
        · exact Or.inr ⟨(q.1, ⟨q.2.1, q.2.2.1, hq⟩), Subtype.ext hqy⟩] at h
    exact ⟨h⟩
  exact hca (hL.symm.trans ((PreconnectedSpace.constant this x.1.continuous).trans hR))

section Squares

open PrismModel

/-- The boundary of two prisms glued along their ends is the image of the rests. -/
theorem boundary_prisms {k : ℕ} {Y : Manifold k} {p : BoundaryPart (below Y) Y}
    {p' : BoundaryPart (above Y) Y} (hp : ∀ y, (p.incl y).1.1 = y ∧ ((p.incl y).1.2 : ℝ) = 0)
    (hp' : ∀ y, (p'.incl y).1.1 = y ∧ ((p'.incl y).1.2 : ℝ) = 1) :
    (PrismModel.glued hp hp').total.boundarySet =
      range (BoundaryPart.restsMap (PrismModel.glued hp hp')) := by
  ext ⟨y, x, hx⟩
  refine (Y.mem_boundarySet_cylinder ((show (-1 : ℝ) < 0 by norm_num).trans (zero_lt_one' ℝ))
    (y, ⟨x, hx⟩)).trans ?_
  constructor
  · intro hb
    rcases le_or_gt x 0 with h | h
    · have hm : ((y, ⟨x, hx.1, h⟩) : below Y) ∈ (below Y).boundarySet :=
        (Y.mem_boundarySet_cylinder _ _).2 (hb.imp id fun h' => h'.imp id
          fun h' => by linarith [show x = 1 from h'])
      obtain ⟨a, ha⟩ : (⟨_, hm⟩ : (below Y).boundary) ∈ range p.restIncl := by
        rcases p.mem_range_or ⟨_, hm⟩ with ⟨z, hz⟩ | ha
        · have h₀ : x = 0 := (congrArg (fun w : (below Y).boundary => (w.1.2 : ℝ)) hz).symm.trans
            (hp z).2
          have h₁ : z = y := (hp z).1.symm.trans
            (congrArg (fun w : (below Y).boundary => w.1.1) hz)
          have hy : y ∈ Y.rim := hb.resolve_right fun hb => by
            rcases hb with hb | hb <;> linarith [show x = _ from hb]
          obtain ⟨a, ha⟩ := (p.incl_mem_range_restIncl_iff z).2 (h₁ ▸ hy)
          exact ⟨a, ha.trans hz⟩
        · exact ha
      exact ⟨Sum.inl a, Prod.ext (congrArg (fun w : (below Y).boundary => w.1.1) ha :)
        (Subtype.ext (congrArg (fun w : (below Y).boundary => (w.1.2 : ℝ)) ha :))⟩
    · have hm : ((y, ⟨x + 1, by linarith, by linarith [hx.2]⟩) : above Y) ∈
          (above Y).boundarySet := (Y.mem_boundarySet_cylinder _ _).2 (hb.imp id fun hb => Or.inr (by
            rcases hb with hb | hb
            · linarith [show x = -1 from hb]
            · show x + 1 = 2; linarith [show x = 1 from hb]))
      obtain ⟨a, ha⟩ : (⟨_, hm⟩ : (above Y).boundary) ∈ range p'.restIncl := by
        refine (p'.mem_range_or ⟨_, hm⟩).resolve_left ?_
        rintro ⟨z, hz⟩
        have := (congrArg (fun w : (above Y).boundary => (w.1.2 : ℝ)) hz).symm.trans (hp' z).2
        linarith [show x + 1 = 1 from this]
      refine ⟨Sum.inr a, Prod.ext (congrArg (fun w : (above Y).boundary => w.1.1) ha :)
        (Subtype.ext ?_)⟩
      show ((p'.restIncl a).1.2 : ℝ) - 1 = x
      rw [show ((p'.restIncl a).1.2 : ℝ) = x + 1 from
        congrArg (fun w : (above Y).boundary => (w.1.2 : ℝ)) ha]
      ring
  · rintro ⟨a | a, ha⟩ <;> obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 ha
    · replace h₁ : (p.restIncl a).1.1 = y := h₁
      have h₂ : ((p.restIncl a).1.2 : ℝ) = x := congrArg Subtype.val h₂
      rcases (Y.mem_boundarySet_cylinder _ _).1 (p.restIncl a).2 with hy | hy | hy
      · exact Or.inl (show y ∈ Y.rim from h₁ ▸ hy)
      · exact Or.inr (Or.inl (h₂.symm.trans hy))
      · have hz : p.incl (p.restIncl a).1.1 = p.restIncl a :=
          Subtype.ext (Prod.ext (hp _).1 (Subtype.ext ((hp _).2.trans hy.symm)))
        exact Or.inl (show y ∈ Y.rim from
          h₁ ▸ (p.incl_mem_range_restIncl_iff _).1 ⟨a, hz.symm⟩)
    · replace h₁ : (p'.restIncl a).1.1 = y := h₁
      have h₂ : ((p'.restIncl a).1.2 : ℝ) - 1 = x := congrArg Subtype.val h₂
      rcases (Y.mem_boundarySet_cylinder _ _).1 (p'.restIncl a).2 with hy | hy | hy
      · exact Or.inl (show y ∈ Y.rim from h₁ ▸ hy)
      · have hz : p'.incl (p'.restIncl a).1.1 = p'.restIncl a :=
          Subtype.ext (Prod.ext (hp' _).1 (Subtype.ext ((hp' _).2.trans hy.symm)))
        exact Or.inl (show y ∈ Y.rim from
          h₁ ▸ (p'.incl_mem_range_restIncl_iff _).1 ⟨a, hz.symm⟩)
      · exact Or.inr (Or.inr (show x = 1 by
          linarith [show ((p'.restIncl a).1.2 : ℝ) = 2 from hy]))

/-- Two squares glued along a side: a boundary value may split along the two end points of that
side, with parts that restrict to one value there; it is then their common extension. -/
theorem exists_splits_squares (b : Bool) :
    ∃ (W : squareTop.GluedAlong squareBottom) (d : (maps 2 Bool).BoundaryValue interval)
      (c : (maps 2 Bool).Field W.total.boundary) (cM : (maps 2 Bool).Field squareTop.rest)
      (cM' : (maps 2 Bool).Field squareBottom.rest),
      squareTop.Restricts d cM ∧ squareBottom.Restricts d cM' ∧
        BoundaryPart.Splits W c cM cM' ∧ ∀ z, c.1 z = b := by
  let W := PrismModel.glued (p := squareTop) (p' := squareBottom) (fun _ => ⟨rfl, rfl⟩)
    (fun _ => ⟨rfl, rfl⟩)
  obtain ⟨h, hh⟩ := BoundaryPart.exists_restsGluing W (boundary_prisms _ _)
  refine ⟨W, (⟨⟨fun _ => b, continuous_const⟩, by norm_num⟩ : MapField 2 Bool interval.boundary),
    ⟨⟨fun _ => b, continuous_const⟩, by norm_num⟩, ⟨⟨fun _ => b, continuous_const⟩, by norm_num⟩,
    ⟨⟨fun _ => b, continuous_const⟩, by norm_num⟩, MapField.ext fun _ => rfl,
    MapField.ext fun _ => rfl, ⟨h, hh, (glueAlong_eq_some _ _ _).2 fun r => ?_⟩, fun _ => rfl⟩
  rcases r with r | r <;> rfl

end Squares

end BlobComplex.BoundaryFieldsSanity

end
