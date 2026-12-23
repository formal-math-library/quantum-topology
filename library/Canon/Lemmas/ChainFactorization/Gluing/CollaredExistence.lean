/-
Collared gluings exist.
-/
import Canon.Lemmas.ChainFactorization.Gluing.Cylinder
import Canon.Lemmas.ChainFactorization.Gluing.GluedManifold

/-!
# Collared gluings exist

`M ∪ (Y × [0, 1]) ∪ M'` is the gluing of the disjoint union of `M` and `M'` to the cylinder on
`Y` along two copies of `Y`: those in the boundaries of `M` and `M'`, and the two ends.

## Main results

* `BlobComplex.BoundaryPart.nonempty_collaredGluing`: there is a collared gluing.
-/

open Set Topology

noncomputable section

namespace BlobComplex

namespace Manifold

/-- The rim of a disjoint union is the union of the rims. -/
theorem inl_mem_rim : ∀ {k : ℕ} {X Y : Manifold k} (x : X),
    (Sum.inl x : X.sum Y) ∈ (X.sum Y).rim ↔ x ∈ X.rim
  | 0, _, _, _ => Iff.rfl
  | _ + 1, _, _, x => inl_mem_boundarySet x

/-- The rim of a disjoint union is the union of the rims. -/
theorem inr_mem_rim : ∀ {k : ℕ} {X Y : Manifold k} (y : Y),
    (Sum.inr y : X.sum Y) ∈ (X.sum Y).rim ↔ y ∈ Y.rim
  | 0, _, _, _ => Iff.rfl
  | _ + 1, _, _, y => inr_mem_boundarySet y

/-- The rim of the side of a cylinder lies over the ends. -/
theorem mem_rim_side : ∀ {k : ℕ} (Y : Manifold k) {s t : ℝ} (h : s < t) (a : Y.side h),
    a ∈ (Y.side h).rim ↔ (a.2 : ℝ) = s ∨ (a.2 : ℝ) = t
  | 0, _, _, _, _, a => a.1.2.elim
  | _ + 1, Y, _, _, h, a => by
    refine Iff.trans (Y.boundary.mem_boundarySet_cylinder h a) ?_
    rw [rim_boundary]
    exact (or_congr (iff_false_intro (notMem_empty _)) Iff.rfl).trans (false_or _).to_iff

end Manifold

namespace BoundaryPart

variable {k : ℕ} {M M' : Manifold (k + 1)} {Y Y' : Manifold k}

/-- The disjoint union of two parts of boundaries. -/
def sumPart (p : BoundaryPart M Y) (p' : BoundaryPart M' Y') :
    BoundaryPart (M.sum M') (Y.sum Y') where
  incl := ⟨fun y => Manifold.boundarySum M M' (Sum.map p.incl p'.incl y),
    (Manifold.boundarySum M M').continuous.comp
      (p.incl.continuous.sumMap p'.incl.continuous)⟩
  incl_injective :=
    (Manifold.boundarySum M M').injective.comp (p.incl_injective.sumMap p'.incl_injective)
  rest := p.rest.sum p'.rest
  restIncl := ⟨fun a => Manifold.boundarySum M M' (Sum.map p.restIncl p'.restIncl a),
    (Manifold.boundarySum M M').continuous.comp
      (p.restIncl.continuous.sumMap p'.restIncl.continuous)⟩
  restIncl_injective :=
    (Manifold.boundarySum M M').injective.comp (p.restIncl_injective.sumMap p'.restIncl_injective)
  mem_range_or x := by
    obtain ⟨x, rfl⟩ := (Manifold.boundarySum M M').surjective x
    rcases x with x | x
    · rcases p.mem_range_or x with ⟨y, rfl⟩ | ⟨a, rfl⟩
      exacts [Or.inl ⟨Sum.inl y, rfl⟩, Or.inr ⟨Sum.inl a, rfl⟩]
    · rcases p'.mem_range_or x with ⟨y, rfl⟩ | ⟨a, rfl⟩
      exacts [Or.inl ⟨Sum.inr y, rfl⟩, Or.inr ⟨Sum.inr a, rfl⟩]
  incl_mem_range_restIncl_iff y := by
    rcases y with y | y
    · refine Iff.trans ?_ ((p.incl_mem_range_restIncl_iff y).trans (Manifold.inl_mem_rim y).symm)
      constructor
      · rintro ⟨a | a, h⟩
        · exact ⟨a, Sum.inl.inj ((Manifold.boundarySum M M').injective h)⟩
        · exact absurd ((Manifold.boundarySum M M').injective h) Sum.inr_ne_inl
      · rintro ⟨a, h⟩
        exact ⟨Sum.inl a, congrArg (Manifold.boundarySum M M') (congrArg Sum.inl h)⟩
    · refine Iff.trans ?_ ((p'.incl_mem_range_restIncl_iff y).trans (Manifold.inr_mem_rim y).symm)
      constructor
      · rintro ⟨a | a, h⟩
        · exact absurd ((Manifold.boundarySum M M').injective h) Sum.inl_ne_inr
        · exact ⟨a, Sum.inr.inj ((Manifold.boundarySum M M').injective h)⟩
      · rintro ⟨a, h⟩
        exact ⟨Sum.inr a, congrArg (Manifold.boundarySum M M') (congrArg Sum.inr h)⟩
  restIncl_mem_range_incl_iff y := by
    rcases y with y | y
    · refine Iff.trans ?_ ((p.restIncl_mem_range_incl_iff y).trans (Manifold.inl_mem_rim y).symm)
      constructor
      · rintro ⟨a | a, h⟩
        · exact ⟨a, Sum.inl.inj ((Manifold.boundarySum M M').injective h)⟩
        · exact absurd ((Manifold.boundarySum M M').injective h) Sum.inr_ne_inl
      · rintro ⟨a, h⟩
        exact ⟨Sum.inl a, congrArg (Manifold.boundarySum M M') (congrArg Sum.inl h)⟩
    · refine Iff.trans ?_ ((p'.restIncl_mem_range_incl_iff y).trans (Manifold.inr_mem_rim y).symm)
      constructor
      · rintro ⟨a | a, h⟩
        · exact absurd ((Manifold.boundarySum M M').injective h) Sum.inl_ne_inr
        · exact ⟨a, Sum.inr.inj ((Manifold.boundarySum M M').injective h)⟩
      · rintro ⟨a, h⟩
        exact ⟨Sum.inr a, congrArg (Manifold.boundarySum M M') (congrArg Sum.inr h)⟩

/-- The two ends of a cylinder, as a part of its boundary; the rest is the side. -/
def cylinderEndsPart (Y : Manifold k) {s t : ℝ} (h : s < t) :
    BoundaryPart (Y.cylinder h) (Y.sum Y) where
  incl := ⟨fun y => Y.cylinderParts h (Sum.inl y),
    (Y.continuous_cylinderParts h).comp continuous_inl⟩
  incl_injective a b he := by
    have he' := congrArg (fun x : (Y.cylinder h).boundary => x.1) he
    have h₁ := congrArg Prod.fst he'
    have h₂ := congrArg (fun x : Y.cylinder h => (x.2 : ℝ)) he'
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl h₁
    · exact absurd h₂ h.ne
    · exact absurd h₂ h.ne'
    · exact congrArg Sum.inr h₁
  rest := Y.side h
  restIncl := Y.sideIncl h
  restIncl_injective a b he := Prod.ext
    (Subtype.ext (congrArg (fun x : (Y.cylinder h).boundary => x.1.1) he))
    (congrArg (fun x : (Y.cylinder h).boundary => x.1.2) he)
  mem_range_or x := by
    obtain ⟨x | x, rfl⟩ := Y.cylinderParts_surjective h x
    exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]
  incl_mem_range_restIncl_iff y := by
    constructor
    · rintro ⟨a, ha⟩
      have h₁ := congrArg (fun x : (Y.cylinder h).boundary => x.1.1) ha
      rcases y with y | y
      · exact (Manifold.inl_mem_rim y).2 (show y ∈ Y.rim from (show a.1.1 = y from h₁) ▸ a.1.2)
      · exact (Manifold.inr_mem_rim y).2 (show y ∈ Y.rim from (show a.1.1 = y from h₁) ▸ a.1.2)
    · intro hy
      rcases y with y | y
      · exact ⟨(⟨y, (Manifold.inl_mem_rim y).1 hy⟩, ⟨s, left_mem_Icc.2 h.le⟩), rfl⟩
      · exact ⟨(⟨y, (Manifold.inr_mem_rim y).1 hy⟩, ⟨t, right_mem_Icc.2 h.le⟩), rfl⟩
  restIncl_mem_range_incl_iff a := by
    rw [Manifold.mem_rim_side]
    constructor
    · rintro ⟨y | y, hy⟩
      · exact Or.inl (congrArg (fun x : (Y.cylinder h).boundary => (x.1.2 : ℝ)) hy).symm
      · exact Or.inr (congrArg (fun x : (Y.cylinder h).boundary => (x.1.2 : ℝ)) hy).symm
    · rintro (ha | ha)
      · exact ⟨Sum.inl a.1.1, Subtype.ext (Prod.ext rfl (Subtype.ext ha.symm))⟩
      · exact ⟨Sum.inr a.1.1, Subtype.ext (Prod.ext rfl (Subtype.ext ha.symm))⟩

variable (p : BoundaryPart M Y) (p' : BoundaryPart M' Y)

/-- There is a collared gluing. -/
theorem nonempty_collaredGluing : Nonempty (CollaredGluing p p') := by
  obtain ⟨W, hW⟩ :=
    exists_gluedAlong (p.sumPart p') (cylinderEndsPart Y (zero_lt_one' ℝ))
  have inl_inj : ∀ a b, W.gluing.proj (Sum.inl a) = W.gluing.proj (Sum.inl b) → a = b := by
    intro a b h
    rcases (W.gluing.proj_eq_iff _ _).1 h with e | ⟨q, ⟨-, e⟩ | ⟨e, -⟩⟩
    · exact Sum.inl.inj e
    all_goals
      obtain ⟨y, rfl⟩ := W.seamEquiv.surjective q
      exact absurd (e.trans (W.snd_eq y)) Sum.inl_ne_inr
  have inr_inj : ∀ a b, W.gluing.proj (Sum.inr a) = W.gluing.proj (Sum.inr b) → a = b := by
    intro a b h
    rcases (W.gluing.proj_eq_iff _ _).1 h with e | ⟨q, ⟨e, -⟩ | ⟨-, e⟩⟩
    · exact Sum.inr.inj e
    all_goals
      obtain ⟨y, rfl⟩ := W.seamEquiv.surjective q
      exact absurd (e.trans (W.fst_eq y)) Sum.inr_ne_inl
  have mixed : ∀ a b, W.gluing.proj (Sum.inl a) = W.gluing.proj (Sum.inr b) ↔
      ∃ y, a = ((p.sumPart p').incl y).1 ∧
        b = ((cylinderEndsPart Y (zero_lt_one' ℝ)).incl y).1 := by
    intro a b
    constructor
    · intro h
      rcases (W.gluing.proj_eq_iff _ _).1 h with e | ⟨q, ⟨e, e'⟩ | ⟨e, e'⟩⟩
      · exact absurd e Sum.inl_ne_inr
      all_goals obtain ⟨y, rfl⟩ := W.seamEquiv.surjective q
      · exact ⟨y, Sum.inl.inj (e.trans (W.fst_eq y)), Sum.inr.inj (e'.trans (W.snd_eq y))⟩
      · exact absurd (e.trans (W.snd_eq y)) Sum.inl_ne_inr
    · rintro ⟨y, rfl, rfl⟩
      exact (W.gluing.proj_eq_iff _ _).2 (Or.inr ⟨W.seamEquiv y,
        Or.inl ⟨(W.fst_eq y).symm, (W.snd_eq y).symm⟩⟩)
  refine ⟨{
    total := W.total
    left := W.gluing.proj.comp ⟨fun m => Sum.inl (Sum.inl m),
      continuous_inl.comp continuous_inl⟩
    collar := W.gluing.proj.comp ⟨Sum.inr, continuous_inr⟩
    right := W.gluing.proj.comp ⟨fun m => Sum.inl (Sum.inr m),
      continuous_inl.comp continuous_inr⟩
    left_injective := fun a b h => Sum.inl.inj (inl_inj _ _ h)
    collar_injective := fun a b h => inr_inj _ _ h
    right_injective := fun a b h => Sum.inr.inj (inl_inj _ _ h)
    mem_range_or := fun x => by
      obtain ⟨(m | m) | q, rfl⟩ := W.gluing.proj_surjective x
      exacts [Or.inl ⟨m, rfl⟩, Or.inr (Or.inr ⟨m, rfl⟩), Or.inr (Or.inl ⟨q, rfl⟩)]
    left_eq_collar_iff := fun m q => (mixed (Sum.inl m) q).trans ⟨?_, ?_⟩
    right_eq_collar_iff := fun m q => (mixed (Sum.inr m) q).trans ⟨?_, ?_⟩
    left_ne_right := fun m m' h => Sum.inl_ne_inr (inl_inj _ _ h)
    boundarySet_eq := ?_ }⟩
  · rintro ⟨y | y, hm, hq⟩
    · exact ⟨hq ▸ (Sum.inl.inj hm).symm, hq ▸ rfl⟩
    · exact absurd hm Sum.inl_ne_inr
  · rintro ⟨hm, hq⟩
    exact ⟨Sum.inl q.1, congrArg Sum.inl hm.symm, Prod.ext rfl (Subtype.ext hq)⟩
  · rintro ⟨y | y, hm, hq⟩
    · exact absurd hm Sum.inr_ne_inl
    · exact ⟨hq ▸ (Sum.inr.inj hm).symm, hq ▸ rfl⟩
  · rintro ⟨hm, hq⟩
    exact ⟨Sum.inr q.1, congrArg Sum.inr hm.symm, Prod.ext rfl (Subtype.ext hq)⟩
  · rw [hW]
    ext x
    constructor
    · rintro ⟨(a | a) | a, rfl⟩
      exacts [Or.inl (Or.inl ⟨a, rfl⟩), Or.inl (Or.inr ⟨a, rfl⟩),
        Or.inr ⟨((Y.sideIncl (zero_lt_one' ℝ)) a).1, a.1.2, rfl⟩]
    · rintro ((⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨⟨y, t⟩, hy, rfl⟩)
      exacts [⟨Sum.inl (Sum.inl a), rfl⟩, ⟨Sum.inl (Sum.inr a), rfl⟩,
        ⟨Sum.inr (⟨y, hy⟩, t), rfl⟩]

end BoundaryPart

end BlobComplex

end
