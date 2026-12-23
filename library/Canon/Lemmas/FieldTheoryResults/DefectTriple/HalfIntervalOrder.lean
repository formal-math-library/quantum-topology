/-
The order of the intervals under a morphism of families of plain and half open intervals.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.HalfCubes
import Canon.Lemmas.InfinityCat.OperadicNerveMember

/-!
# The order of intervals in a morphism of families

A morphism of families of plain and half open intervals sends every interval to an interval of
the target or drops it, and orders from left to right the intervals with one target.  These data
are constant on paths, and the morphisms with given data are a convex set in their coefficients.

## Main definitions and results

* `FieldTheoryResults.DefectTriple.HalfIntervals.pointTarget`, `pointPart`: a morphism point by point.
* `FieldTheoryResults.DefectTriple.HalfIntervals.SameOrder`: two morphisms with the same data.
* `FieldTheoryResults.DefectTriple.HalfIntervals.sameOrder_of_path`: it holds along paths.
* `FieldTheoryResults.DefectTriple.HalfIntervals.exists_contraction`: the morphisms with the same data as
  a given one contract to it.
-/

open CategoryTheory Topology FactorizationHomology InfinityCat ChainFactorization
open scoped unitInterval

noncomputable section

namespace FieldTheoryResults.DefectTriple.HalfIntervals

/-- Finite families of unions of plain and half open intervals. -/
abbrev Families : Type 1 :=
  OperadicNerve.Fam (HalfCubes.points 0) (HalfCubes.continuous_comp (d := 0))

/-- The intervals of a family. -/
abbrev Pts (X : Families) : Type :=
  Σ i : Fin X.1, Fin (X.2 i).card

/-- The left end of the image of a rectilinear map of the interval. -/
def lo (ρ : RectMap 1) : ℝ :=
  ρ.shift 0 - ρ.scale 0

/-- The right end of the image of a rectilinear map of the interval. -/
def hi (ρ : RectMap 1) : ℝ :=
  ρ.shift 0 + ρ.scale 0

/-- The left end is left of the right end. -/
theorem lo_lt_hi (ρ : RectMap 1) : lo ρ < hi ρ := by
  unfold lo hi
  linarith [ρ.scale_pos 0]

/-- Two rectilinear maps have their images one after the other. -/
def Apart (ρ τ' : RectMap 1) : Prop :=
  hi ρ ≤ lo τ' ∨ hi τ' ≤ lo ρ

/-- Images one after the other are disjoint. -/
theorem disjoint_of_apart {ρ τ' : RectMap 1} (h : Apart ρ τ') :
    Disjoint (Set.range ρ.apply) (Set.range τ'.apply) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, rfl⟩ ⟨z, hz⟩
  have hz0 : τ'.scale 0 * z.1 0 + τ'.shift 0 = ρ.scale 0 * y.1 0 + ρ.shift 0 :=
    congrFun (congrArg Subtype.val hz) 0
  have hy := y.2 0
  have hz' := z.2 0
  have := ρ.scale_pos 0
  have := τ'.scale_pos 0
  unfold Apart lo hi at h
  rw [abs_lt] at hy hz'
  rcases h with h | h <;> nlinarith

/-- Disjoint images lie one after the other. -/
theorem apart_of_disjoint {ρ τ' : RectMap 1}
    (h : Disjoint (Set.range ρ.apply) (Set.range τ'.apply)) : Apart ρ τ' := by
  by_contra hne
  unfold Apart at hne
  push Not at hne
  obtain ⟨h₁, h₂⟩ := hne
  obtain ⟨z, hz⟩ : ∃ z, z ∈ Set.Ioo (max (lo ρ) (lo τ')) (min (hi ρ) (hi τ')) :=
    Set.nonempty_Ioo.2 (max_lt (lt_min (lo_lt_hi ρ) h₂) (lt_min h₁ (lo_lt_hi τ')))
  have hpre : ∀ τ : RectMap 1, z ∈ Set.Ioo (lo τ) (hi τ) → ∃ y : Cube 1, τ.affine y.1 0 = z ∧
      True := fun τ hτ => by
    have hs := τ.scale_pos 0
    unfold lo hi at hτ
    refine ⟨⟨fun _ => (z - τ.shift 0) / τ.scale 0, fun i => ?_⟩, ?_, trivial⟩
    · rw [abs_lt, lt_div_iff₀ hs, div_lt_iff₀ hs]
      constructor <;> linarith [hτ.1, hτ.2]
    · show τ.scale 0 * ((z - τ.shift 0) / τ.scale 0) + τ.shift 0 = z
      field_simp
      ring
  obtain ⟨y, hy, -⟩ := hpre ρ ⟨(le_max_left _ _).trans_lt hz.1, hz.2.trans_le (min_le_left _ _)⟩
  obtain ⟨w, hw, -⟩ := hpre τ' ⟨(le_max_right _ _).trans_lt hz.1, hz.2.trans_le (min_le_right _ _)⟩
  refine Set.disjoint_left.1 h ⟨y, rfl⟩ ⟨w, Subtype.ext (funext fun i => ?_)⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  exact hw.trans hy.symm

/-- Maps one after the other are ordered by their left ends. -/
theorem Apart.lo_lt_iff {ρ τ' : RectMap 1} (h : Apart ρ τ') : lo ρ < lo τ' ↔ hi ρ ≤ lo τ' := by
  have := lo_lt_hi ρ
  have := lo_lt_hi τ'
  rcases h with h | h
  · exact ⟨fun _ => h, fun _ => by linarith⟩
  · exact ⟨fun _ => by linarith, fun _ => by linarith⟩

/-- Maps one after the other have different left ends. -/
theorem Apart.lo_ne {ρ τ' : RectMap 1} (h : Apart ρ τ') : lo ρ ≠ lo τ' := by
  have := lo_lt_hi ρ
  have := lo_lt_hi τ'
  rcases h with h | h <;> intro heq <;> linarith

variable {X Y Z : Families}

/-- The interval to which a morphism sends an interval, if it keeps it. -/
def pointTarget (F : X ⟶ Y) (p : Pts X) : Option (Pts Y) :=
  Sum.elim (fun _ => none) (fun q => some ⟨q.1, HalfCubes.target q.2 p.2⟩) (F.1 p.1)

/-- The rectilinear map that a morphism is on an interval; the identity on a dropped one. -/
def pointPart (F : X ⟶ Y) (p : Pts X) : RectMap 1 :=
  Sum.elim (fun _ => RectMap.one) (fun q => HalfCubes.part q.2 p.2) (F.1 p.1)

/-- A kept interval, read off from the component of its member. -/
theorem pointTarget_of_eq {F : X ⟶ Y} {i : Fin X.1} {j : Fin Y.1} {f : X.2 i ⟶ Y.2 j}
    (h : F.1 i = Sum.inr ⟨j, f⟩) (c : Fin (X.2 i).card) :
    pointTarget F ⟨i, c⟩ = some ⟨j, HalfCubes.target f c⟩ ∧
      pointPart F ⟨i, c⟩ = HalfCubes.part f c := by
  simp [pointTarget, pointPart, h]

/-- A kept interval has a component. -/
theorem exists_component {F : X ⟶ Y} {p : Pts X} {q : Pts Y} (h : pointTarget F p = some q) :
    ∃ f : X.2 p.1 ⟶ Y.2 q.1, F.1 p.1 = Sum.inr ⟨q.1, f⟩ ∧ HalfCubes.target f p.2 = q.2 ∧
      HalfCubes.part f p.2 = pointPart F p := by
  obtain ⟨i, c⟩ := p
  rcases hF : F.1 i with u | ⟨j, f⟩
  · simp [pointTarget, hF] at h
  · obtain ⟨h₁, h₂⟩ := pointTarget_of_eq hF c
    rw [h₁] at h
    cases h
    exact ⟨f, rfl, rfl, h₂.symm⟩

/-- Two intervals with one target lie one after the other. -/
theorem apart_of_pointTarget_eq (F : X ⟶ Y) {p q : Pts X} (hpq : p ≠ q) {r : Pts Y}
    (hp : pointTarget F p = some r) (hq : pointTarget F q = some r) :
    Apart (pointPart F p) (pointPart F q) := by
  obtain ⟨f, hf, hft, hfp⟩ := exists_component hp
  obtain ⟨g, hg, hgt, hgp⟩ := exists_component hq
  rw [← hfp, ← hgp]
  refine apart_of_disjoint (Set.disjoint_left.2 ?_)
  rintro z ⟨y, rfl⟩ ⟨w, hw⟩
  have hval : f.1.map (p.2, y) = g.1.map (q.2, w) := by
    rw [HalfCubes.map_points, HalfCubes.map_points, hft, hgt, hw]
  by_cases hij : p.1 = q.1
  · obtain ⟨i, c⟩ := p
    obtain ⟨i', c'⟩ := q
    change i = i' at hij
    subst hij
    have hfg : f = g := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hf.symm.trans hg))).2
    subst hfg
    have hc : c = c' := congrArg Prod.fst (f.1.injective_map hval)
    subst hc
    exact hpq rfl
  · exact Set.disjoint_left.1 (F.2.2 p.1 q.1 r.1 f g hij hf hg)
      (⟨(p.2, y), rfl⟩ : f.1.map (p.2, y) ∈ Set.range ((HalfCubes.points 0).map f))
      ⟨(q.2, w), hval.symm⟩

/-- A composite, point by point. -/
theorem pointTarget_comp (F : X ⟶ Y) (G : Y ⟶ Z) (p : Pts X) :
    pointTarget (F ≫ G) p = (pointTarget F p).bind (pointTarget G) := by
  obtain ⟨i, c⟩ := p
  change Sum.elim _ _ (OperadicNerve.Fam.compComponent (F.1 i) G.1) = _
  rcases hF : F.1 i with u | ⟨j, f⟩
  · simp [pointTarget, hF, OperadicNerve.Fam.compComponent]
  · rcases hG : G.1 j with u | ⟨m, g⟩
    · simp [pointTarget, hF, hG, OperadicNerve.Fam.compComponent]
    · simp [pointTarget, hF, hG, OperadicNerve.Fam.compComponent, Sigma.map,
        HalfCubes.target_comp]

/-- The part of a composite on an interval that both morphisms keep. -/
theorem pointPart_comp (F : X ⟶ Y) (G : Y ⟶ Z) {p : Pts X} {q : Pts Y} {r : Pts Z}
    (hp : pointTarget F p = some q) (hq : pointTarget G q = some r) :
    pointPart (F ≫ G) p = (pointPart G q).comp (pointPart F p) := by
  obtain ⟨f, hf, hft, hfp⟩ := exists_component hp
  obtain ⟨g, hg, -, hgp⟩ := exists_component hq
  have h : (F ≫ G).1 p.1 = Sum.inr ⟨r.1, f ≫ g⟩ :=
    (OperadicNerve.Fam.compComponent_eq_inr_iff _ _ _ _).2 ⟨q.1, f, g, hf, hg, rfl⟩
  rw [(pointTarget_of_eq h p.2).2, HalfCubes.part_comp, hft, hfp, hgp]

/-- Two morphisms have the same data: the same indices, the same targets and, among the intervals
with one target, the same order. -/
def SameOrder (F G : X ⟶ Y) : Prop :=
  OperadicNerve.Fam.Hom.index F = OperadicNerve.Fam.Hom.index G ∧
    pointTarget F = pointTarget G ∧
      ∀ p q r, p ≠ q → pointTarget F p = some r → pointTarget F q = some r →
        (lo (pointPart F p) < lo (pointPart F q) ↔ lo (pointPart G p) < lo (pointPart G q))

/-- A morphism has its own data. -/
theorem SameOrder.refl (F : X ⟶ Y) : SameOrder F F :=
  ⟨rfl, rfl, fun _ _ _ _ _ _ => Iff.rfl⟩

/-- Having the same data is symmetric. -/
theorem SameOrder.symm {F G : X ⟶ Y} (h : SameOrder F G) : SameOrder G F :=
  ⟨h.1.symm, h.2.1.symm, fun p q r hpq hp hq =>
    (h.2.2 p q r hpq (h.2.1 ▸ hp) (h.2.1 ▸ hq)).symm⟩

/-- Having the same data is transitive. -/
theorem SameOrder.trans {F G H : X ⟶ Y} (h : SameOrder F G) (h' : SameOrder G H) :
    SameOrder F H :=
  ⟨h.1.trans h'.1, h.2.1.trans h'.2.1, fun p q r hpq hp hq =>
    (h.2.2 p q r hpq hp hq).trans (h'.2.2 p q r hpq (h.2.1 ▸ hp) (h.2.1 ▸ hq))⟩

/-! ### The data are constant on paths -/

/-- The target of an interval is locally constant. -/
theorem isLocallyConstant_pointTarget (p : Pts X) :
    IsLocallyConstant fun F : X ⟶ Y => pointTarget F p := by
  have h : IsLocallyConstant fun c : OperadicNerve.Fam.Component X Y p.1 =>
      (Sum.elim (fun _ => none) (fun q => some ⟨q.1, HalfCubes.target q.2 p.2⟩) c :
        Option (Pts Y)) := fun s => by
    rw [isOpen_sum_iff, isOpen_sigma_iff]
    refine ⟨isOpen_discrete _, fun j => ?_⟩
    exact (isOpen_discrete {t : Fin (Y.2 j).card | some (⟨j, t⟩ : Pts Y) ∈ s}).preimage
      (HalfCubes.continuous_target p.2)
  exact h.comp_continuous ((continuous_apply p.1).comp continuous_subtype_val)

/-- The part on an interval is continuous. -/
theorem continuous_pointPart (p : Pts X) : Continuous fun F : X ⟶ Y => pointPart F p :=
  (Continuous.sumElim continuous_const (continuous_sigma fun _ =>
    HalfCubes.continuous_part p.2)).comp ((continuous_apply p.1).comp continuous_subtype_val)

/-- The left end depends continuously on the map. -/
theorem continuous_lo : Continuous lo :=
  ((continuous_apply 0).comp RectMap.continuous_shift).sub
    ((continuous_apply 0).comp RectMap.continuous_scale)

/-- Morphisms in a preconnected family have the same data. -/
theorem sameOrder_of_path {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (γ : C(T, X ⟶ Y)) (t t' : T) : SameOrder (γ t) (γ t') := by
  have htgt : ∀ s, pointTarget (γ s) = pointTarget (γ t) := fun s => funext fun p =>
    ((isLocallyConstant_pointTarget p).comp_continuous γ.continuous).apply_eq_of_preconnectedSpace
      s t
  refine ⟨((OperadicNerve.Fam.isLocallyConstant_hom_index X Y).comp_continuous
    γ.continuous).apply_eq_of_preconnectedSpace t t', (htgt t').symm, fun p q r hpq hp hq => ?_⟩
  let φ : T → ℝ := fun s => lo (pointPart (γ s) q) - lo (pointPart (γ s) p)
  have hφ : Continuous φ :=
    (continuous_lo.comp ((continuous_pointPart q).comp γ.continuous)).sub
      (continuous_lo.comp ((continuous_pointPart p).comp γ.continuous))
  have hne : ∀ s, φ s ≠ 0 := fun s h0 => (apart_of_pointTarget_eq (γ s) hpq
    ((htgt s).symm ▸ hp) ((htgt s).symm ▸ hq)).lo_ne (sub_eq_zero.1 h0).symm
  have key : ∀ a b, 0 < φ a → 0 < φ b := fun a b ha => by
    by_contra hb
    obtain ⟨s, hs⟩ := intermediate_value_univ b a hφ ⟨not_lt.1 hb, ha.le⟩
    exact hne s hs
  exact ⟨fun h => sub_pos.1 (key t t' (sub_pos.2 h)), fun h => sub_pos.1 (key t' t (sub_pos.2 h))⟩

/-! ### Changing the coefficients -/

/-- The convex combination of two rectilinear maps at a time. -/
def mix (ρ τ' : RectMap 1) (t : I) : RectMap 1 :=
  RectMap.lerp ρ τ' t

/-- Convex combinations depend continuously on everything. -/
theorem continuous_mix : Continuous fun q : (RectMap 1 × RectMap 1) × I => mix q.1.1 q.1.2 q.2 := by
  have hs : Continuous fun q : (RectMap 1 × RectMap 1) × I =>
      (1 - (q.2 : ℝ)) := continuous_const.sub (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous fun q : (RectMap 1 × RectMap 1) × I => (q.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
  · exact continuous_pi fun i => (hs.mul ((continuous_apply i).comp (RectMap.continuous_scale.comp
      (continuous_fst.comp continuous_fst)))).add (ht.mul ((continuous_apply i).comp
        (RectMap.continuous_scale.comp (continuous_snd.comp continuous_fst))))
  · exact continuous_pi fun i => (hs.mul ((continuous_apply i).comp (RectMap.continuous_shift.comp
      (continuous_fst.comp continuous_fst)))).add (ht.mul ((continuous_apply i).comp
        (RectMap.continuous_shift.comp (continuous_snd.comp continuous_fst))))

/-- Maps in one order mix to maps in that order. -/
theorem hi_mix_le_lo_mix {ρ τ' ρ' τ₂ : RectMap 1} (h : hi ρ ≤ lo τ') (h' : hi ρ' ≤ lo τ₂) (t : I) :
    hi (mix ρ ρ' t) ≤ lo (mix τ' τ₂ t) := by
  have h1 := t.2.2
  have h0 := t.2.1
  unfold hi lo at *
  change (1 - (t : ℝ)) * ρ.shift 0 + t * ρ'.shift 0 + ((1 - (t : ℝ)) * ρ.scale 0 + t * ρ'.scale 0) ≤
    (1 - (t : ℝ)) * τ'.shift 0 + t * τ₂.shift 0 - ((1 - (t : ℝ)) * τ'.scale 0 + t * τ₂.scale 0)
  nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left h' h0]

/-- The coefficients `ρ` fit a morphism: half open intervals keep their ends and the intervals
with one target lie one after the other. -/
def Fits (F : X ⟶ Y) (ρ : Pts X → RectMap 1) : Prop :=
  (∀ p r, pointTarget F p = some r → (X.2 p.1).marked p.2 = true →
      (ρ p).scale 0 + (ρ p).shift 0 = 1) ∧
    ∀ p q r, p ≠ q → pointTarget F p = some r → pointTarget F q = some r → Apart (ρ p) (ρ q)

/-- The intervals of one member under fitting coefficients are disjoint. -/
theorem injective_rectMap_of_fits {F : X ⟶ Y} {ρ : Pts X → RectMap 1} (hρ : Fits F ρ) {i : Fin X.1}
    {j : Fin Y.1} {f : X.2 i ⟶ Y.2 j} (hf : F.1 i = Sum.inr ⟨j, f⟩) :
    Function.Injective (rectMap (HalfCubes.target f) fun c => ρ ⟨i, c⟩) := by
  rintro ⟨c, y⟩ ⟨c', y'⟩ h
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  by_cases hc : c = c'
  · subst hc
    exact Prod.ext rfl (RectMap.apply_injective _ h₂)
  · refine absurd ⟨y, rfl⟩ (Set.disjoint_left.1 (disjoint_of_apart (hρ.2 ⟨i, c'⟩ ⟨i, c⟩
      ⟨j, HalfCubes.target f c⟩ (fun e => hc (eq_of_heq (Sigma.mk.inj e).2).symm) ?_
      (pointTarget_of_eq hf c).1)) (⟨y', h₂.symm⟩ : _ ∈ Set.range _))
    rw [(pointTarget_of_eq hf c').1, show HalfCubes.target f c' = HalfCubes.target f c from h₁.symm]

open Classical in
/-- An embedding with the targets of `f` and the coefficients `ρ`, or `f` where these do not make
one. -/
def reshapeEmb {a b : HalfCubes 0} (f : a ⟶ b) (ρ : Fin a.card → RectMap 1) : a ⟶ b :=
  if h : Function.Injective (rectMap (HalfCubes.target f) ρ) ∧
      ∀ c, a.marked c = true → (ρ c).scale 0 + (ρ c).shift 0 = 1 then
    HalfCubes.ofData a b (HalfCubes.target f) ρ h.1 fun c hc =>
      ⟨HalfCubes.marked_target f hc, h.2 c hc⟩
  else f

/-- A reshaped embedding keeps its targets. -/
theorem target_reshapeEmb {a b : HalfCubes 0} (f : a ⟶ b) (ρ : Fin a.card → RectMap 1)
    (c : Fin a.card) : HalfCubes.target (reshapeEmb f ρ) c = HalfCubes.target f c := by
  unfold reshapeEmb
  split_ifs
  · exact HalfCubes.target_ofData _ _ _ _ _ _ c
  · rfl

/-- Fitting coefficients make an embedding of every member. -/
theorem reshapeEmb_valid {F : X ⟶ Y} {ρ : Pts X → RectMap 1} (hρ : Fits F ρ) {i : Fin X.1}
    {j : Fin Y.1} {f : X.2 i ⟶ Y.2 j} (hf : F.1 i = Sum.inr ⟨j, f⟩) :
    Function.Injective (rectMap (HalfCubes.target f) fun c => ρ ⟨i, c⟩) ∧
      ∀ c, (X.2 i).marked c = true → (ρ ⟨i, c⟩).scale 0 + (ρ ⟨i, c⟩).shift 0 = 1 :=
  ⟨injective_rectMap_of_fits hρ hf, fun c hc => hρ.1 ⟨i, c⟩ _ (pointTarget_of_eq hf c).1 hc⟩

/-- The component of a member with new coefficients. -/
def reshapeComponent (F : X ⟶ Y) (ρ : Pts X → RectMap 1) (i : Fin X.1) :
    OperadicNerve.Fam.Component X Y i :=
  Sum.map id (Sigma.map id fun _ f => reshapeEmb f fun c => ρ ⟨i, c⟩) (F.1 i)

/-- A new component is an embedding with the old targets. -/
theorem reshapeComponent_eq_inr {F : X ⟶ Y} {ρ : Pts X → RectMap 1} (hρ : Fits F ρ) {i : Fin X.1}
    {j : Fin Y.1} {g : X.2 i ⟶ Y.2 j} (h : reshapeComponent F ρ i = Sum.inr ⟨j, g⟩) :
    ∃ f, F.1 i = Sum.inr ⟨j, f⟩ ∧ (∀ c, HalfCubes.target g c = HalfCubes.target f c) ∧
      ∀ c, HalfCubes.part g c = ρ ⟨i, c⟩ := by
  unfold reshapeComponent at h
  rcases hF : F.1 i with u | ⟨j', f⟩
  · rw [hF] at h
    exact absurd h Sum.inl_ne_inr
  · rw [hF] at h
    obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
    obtain rfl := eq_of_heq hg
    refine ⟨f, rfl, fun c => target_reshapeEmb f _ c, fun c => ?_⟩
    show HalfCubes.part (reshapeEmb f _) c = _
    unfold reshapeEmb
    rw [dif_pos (reshapeEmb_valid hρ hF)]
    exact HalfCubes.part_ofData _ _ _ _ _ _ c

/-- The points of an embedding, by target and part. -/
theorem points_map_apply {a b : HalfCubes 0} (f : a ⟶ b) (c : Fin a.card) (y : Cube 1) :
    (HalfCubes.points 0).map f (c, y) = (HalfCubes.target f c, (HalfCubes.part f c).apply y) :=
  HalfCubes.map_points f c y

/-- The morphism with the targets of `F` and new coefficients. -/
def reshape (F : X ⟶ Y) (ρ : Pts X → RectMap 1) (hρ : Fits F ρ) : X ⟶ Y :=
  ⟨fun i => reshapeComponent F ρ i, fun i j g _ => g.1.injective_map,
    fun i i' j g g' hii' hg hg' => by
      obtain ⟨f, hf, hgt, hgp⟩ := reshapeComponent_eq_inr hρ hg
      obtain ⟨f', hf', hgt', hgp'⟩ := reshapeComponent_eq_inr hρ hg'
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨⟨c, y⟩, rfl⟩ ⟨⟨c', y'⟩, h⟩
      have h' : ((HalfCubes.target g' c', (HalfCubes.part g' c').apply y') : Fin (Y.2 j).card × _) =
          (HalfCubes.target g c, (HalfCubes.part g c).apply y) :=
        ((points_map_apply g' c' y').symm.trans h).trans (points_map_apply g c y)
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h'
      replace h₁ := (hgt' c').symm.trans (h₁.trans (hgt c))
      replace h₂ : (ρ ⟨i', c'⟩).apply y' = (ρ ⟨i, c⟩).apply y :=
        ((congrArg (fun τ : RectMap 1 => τ.apply y') (hgp' c')).symm.trans h₂).trans
          (congrArg (fun τ : RectMap 1 => τ.apply y) (hgp c))
      refine Set.disjoint_left.1 (disjoint_of_apart (hρ.2 ⟨i', c'⟩ ⟨i, c⟩ ⟨j, HalfCubes.target f c⟩
        (fun e => hii' (congrArg Sigma.fst e).symm) ?_ (pointTarget_of_eq hf c).1))
          ⟨y', rfl⟩ ⟨y, h₂.symm⟩
      rw [(pointTarget_of_eq hf' c').1, h₁]⟩

/-- The new morphism has the old indices. -/
theorem index_reshape (F : X ⟶ Y) (ρ : Pts X → RectMap 1) (hρ : Fits F ρ) :
    OperadicNerve.Fam.Hom.index (reshape F ρ hρ) = OperadicNerve.Fam.Hom.index F := by
  funext i
  change Sum.elim _ _ (Sum.map id _ (F.1 i)) = Sum.elim _ _ (F.1 i)
  rcases F.1 i with u | ⟨j, f⟩ <;> rfl

/-- The new morphism has the old targets. -/
theorem pointTarget_reshape (F : X ⟶ Y) (ρ : Pts X → RectMap 1) (hρ : Fits F ρ) :
    pointTarget (reshape F ρ hρ) = pointTarget F := by
  funext ⟨i, c⟩
  change Sum.elim _ _ (Sum.map id _ (F.1 i)) = Sum.elim _ _ (F.1 i)
  rcases F.1 i with u | ⟨j, f⟩
  · rfl
  · exact congrArg (fun t => some (⟨j, t⟩ : Pts Y)) (target_reshapeEmb f _ c)

/-- The new morphism has the new coefficients on kept intervals. -/
theorem pointPart_reshape (F : X ⟶ Y) (ρ : Pts X → RectMap 1) (hρ : Fits F ρ) {p : Pts X}
    {r : Pts Y} (hp : pointTarget F p = some r) : pointPart (reshape F ρ hρ) p = ρ p := by
  obtain ⟨g, hg, -, hgp⟩ := exists_component ((pointTarget_reshape F ρ hρ).symm ▸ hp)
  obtain ⟨f, -, -, hgp'⟩ := reshapeComponent_eq_inr hρ hg
  rw [← hgp, hgp']

/-- The new morphism depends continuously on the coefficients. -/
theorem continuous_reshape {T : Type*} [TopologicalSpace T] (F : X ⟶ Y)
    (ρ : T → Pts X → RectMap 1) (hc : ∀ p, Continuous fun t => ρ t p) (hρ : ∀ t, Fits F (ρ t)) :
    Continuous fun t => reshape F (ρ t) (hρ t) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  change Continuous fun t => reshapeComponent F (ρ t) i
  unfold reshapeComponent
  rcases hF : F.1 i with u | ⟨j, f⟩
  · exact continuous_const
  · refine continuous_inr.comp (continuous_sigmaMk.comp ?_)
    have h : ∀ t, reshapeEmb f (fun c => ρ t ⟨i, c⟩) = HalfCubes.ofData _ _ (HalfCubes.target f)
        (fun c => ρ t ⟨i, c⟩) (reshapeEmb_valid (hρ t) hF).1
        (fun c hc => ⟨HalfCubes.marked_target f hc, (reshapeEmb_valid (hρ t) hF).2 c hc⟩) :=
      fun t => dif_pos (reshapeEmb_valid (hρ t) hF)
    simp_rw [h]
    exact HalfCubes.continuous_ofData _ _ _ (fun t c => ρ t ⟨i, c⟩) (fun c => hc ⟨i, c⟩) _ _

/-- Morphisms with the same indices, targets and parts are equal. -/
theorem hom_ext {F G : X ⟶ Y}
    (h₁ : OperadicNerve.Fam.Hom.index F = OperadicNerve.Fam.Hom.index G)
    (h₂ : pointTarget F = pointTarget G)
    (h₃ : ∀ p r, pointTarget F p = some r → pointPart F p = pointPart G p) : F = G := by
  refine Subtype.ext (funext fun i => ?_)
  have h₁i := congrFun h₁ i
  rcases hF : F.1 i with u | ⟨j, f⟩
  · rw [OperadicNerve.Fam.Hom.eq_inl_of_index_eq_none G
      (h₁i.symm.trans (OperadicNerve.Fam.Hom.index_of_eq_inl _ hF))]
  · obtain ⟨g, hG⟩ := OperadicNerve.Fam.Hom.exists_of_index_eq_some G
      (h₁i.symm.trans (OperadicNerve.Fam.Hom.index_of_eq_inr _ hF))
    rw [hG]
    refine congrArg (fun e : X.2 i ⟶ Y.2 j => (Sum.inr ⟨j, e⟩ : OperadicNerve.Fam.Component X Y i))
      (HalfCubes.hom_ext (fun c => ?_) fun c => ?_)
    · have h := congrFun h₂ ⟨i, c⟩
      rw [(pointTarget_of_eq hF c).1, (pointTarget_of_eq hG c).1] at h
      exact eq_of_heq (Sigma.mk.inj (Option.some.inj h)).2
    · rw [← (pointTarget_of_eq hF c).2, ← (pointTarget_of_eq hG c).2]
      exact h₃ _ _ (pointTarget_of_eq hF c).1

/-- Coefficients between those of two morphisms with the same data fit. -/
theorem fits_mix {F G : X ⟶ Y} (h : SameOrder F G) (t : I) :
    Fits G fun p => mix (pointPart F p) (pointPart G p) t := by
  refine ⟨fun p r hp hm => ?_, fun p q r hpq hp hq => ?_⟩
  · obtain ⟨f, -, -, hf⟩ := exists_component (h.2.1.symm ▸ hp : pointTarget F p = some r)
    obtain ⟨g, -, -, hg⟩ := exists_component hp
    have e1 := HalfCubes.part_end f hm
    have e2 := HalfCubes.part_end g hm
    rw [hf] at e1
    rw [hg] at e2
    show (1 - (t : ℝ)) * (pointPart F p).scale 0 + t * (pointPart G p).scale 0 +
      ((1 - (t : ℝ)) * (pointPart F p).shift 0 + t * (pointPart G p).shift 0) = 1
    linear_combination (1 - (t : ℝ)) * e1 + (t : ℝ) * e2
  · have hp' : pointTarget F p = some r := h.2.1.symm ▸ hp
    have hq' : pointTarget F q = some r := h.2.1.symm ▸ hq
    have hF := apart_of_pointTarget_eq F hpq hp' hq'
    have hF' := apart_of_pointTarget_eq F hpq.symm hq' hp'
    have hG := apart_of_pointTarget_eq G hpq hp hq
    have hG' := apart_of_pointTarget_eq G hpq.symm hq hp
    rcases lt_or_gt_of_ne hF.lo_ne with hlt | hlt
    · exact Or.inl (hi_mix_le_lo_mix (hF.lo_lt_iff.1 hlt)
        (hG.lo_lt_iff.1 ((h.2.2 p q r hpq hp' hq').1 hlt)) t)
    · exact Or.inr (hi_mix_le_lo_mix (hF'.lo_lt_iff.1 hlt)
        (hG'.lo_lt_iff.1 ((h.2.2 q p r hpq.symm hq' hp').1 hlt)) t)

/-- The morphisms with the data of `G` contract to it. -/
theorem exists_contraction (G : X ⟶ Y) :
    ∃ H : C({F : X ⟶ Y | SameOrder F G} × I, X ⟶ Y),
      (∀ F, H (F, 0) = F.1) ∧ (∀ F, H (F, 1) = G) ∧ ∀ q, SameOrder (H q) G := by
  let ρ : {F : X ⟶ Y | SameOrder F G} × I → Pts X → RectMap 1 := fun q p =>
    mix (pointPart q.1.1 p) (pointPart G p) q.2
  have hρ : ∀ q, Fits G (ρ q) := fun q => fits_mix q.1.2 q.2
  refine ⟨⟨fun q => reshape G (ρ q) (hρ q), continuous_reshape G ρ (fun p => ?_) hρ⟩,
    fun F => ?_, fun F => ?_, fun q => ?_⟩
  · exact continuous_mix.comp ((((continuous_pointPart p).comp (continuous_subtype_val.comp
      continuous_fst)).prodMk continuous_const).prodMk continuous_snd)
  · refine hom_ext ((index_reshape _ _ (hρ (F, 0))).trans F.2.1.symm)
      ((pointTarget_reshape _ _ (hρ (F, 0))).trans F.2.2.1.symm) fun p r hp => ?_
    have hp' : pointTarget G p = some r := pointTarget_reshape _ _ (hρ (F, 0)) ▸ hp
    exact (pointPart_reshape _ _ (hρ (F, 0)) hp').trans (RectMap.lerp_zero _ _)
  · refine hom_ext (index_reshape _ _ (hρ (F, 1))) (pointTarget_reshape _ _ (hρ (F, 1)))
      fun p r hp => ?_
    have hp' : pointTarget G p = some r := pointTarget_reshape _ _ (hρ (F, 1)) ▸ hp
    exact (pointPart_reshape _ _ (hρ (F, 1)) hp').trans (RectMap.lerp_one _ _)
  · refine ⟨index_reshape _ _ (hρ q), pointTarget_reshape _ _ (hρ q), fun p p' r hne hp hp' => ?_⟩
    replace hp : pointTarget G p = some r := pointTarget_reshape _ _ (hρ q) ▸ hp
    replace hp' : pointTarget G p' = some r := pointTarget_reshape _ _ (hρ q) ▸ hp'
    change lo (pointPart (reshape G _ (hρ q)) p) < lo (pointPart (reshape G _ (hρ q)) p') ↔ _
    rw [pointPart_reshape _ _ _ hp, pointPart_reshape _ _ _ hp']
    have hG := apart_of_pointTarget_eq G hne hp hp'
    have hG' := apart_of_pointTarget_eq G hne.symm hp' hp
    have hF := apart_of_pointTarget_eq q.1.1 hne (q.1.2.2.1.symm ▸ hp) (q.1.2.2.1.symm ▸ hp')
    have hF' := apart_of_pointTarget_eq q.1.1 hne.symm (q.1.2.2.1.symm ▸ hp')
      (q.1.2.2.1.symm ▸ hp)
    have hiff := q.1.2.2.2 p p' r hne (q.1.2.2.1.symm ▸ hp) (q.1.2.2.1.symm ▸ hp')
    constructor
    · intro hlt
      by_contra hn
      have hgt : lo (pointPart G p') < lo (pointPart G p) :=
        lt_of_le_of_ne (not_lt.1 hn) hG'.lo_ne
      have hgt' : lo (pointPart q.1.1 p') < lo (pointPart q.1.1 p) :=
        lt_of_le_of_ne (not_lt.1 fun h => hn (hiff.1 h)) hF'.lo_ne
      have hle := hi_mix_le_lo_mix (hF'.lo_lt_iff.1 hgt') (hG'.lo_lt_iff.1 hgt) q.2
      exact absurd hlt (not_lt.2 ((lo_lt_hi _).le.trans hle))
    · intro hlt
      have hle := hi_mix_le_lo_mix (hF.lo_lt_iff.1 (hiff.2 hlt)) (hG.lo_lt_iff.1 hlt) q.2
      exact (lo_lt_hi _).trans_le hle

end FieldTheoryResults.DefectTriple.HalfIntervals
