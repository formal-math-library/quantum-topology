import Canon.CobordismSingularities.Structured.Proofs.Excision.BandPush
import Canon.CobordismSingularities.Structured.Proofs.Excision.ConfigRestrict
import Canon.CobordismSingularities.Structured.Proofs.Excision.SlideBand

/-!
# A full push gives structured configurations their band

A move of the top radial which takes everything beyond half the width of the top collar out of
the band leaves over `r < 1` only points whose classes are those of the deepest stratum below.  So
the pushed configuration has a band, and a band first slid down the collar and then pushed is
that band.

## Main definitions

* `CobordismSingularities.Structured.Excision.IsFullPush σ h c`: a move pushes out everything
  beyond half a width.
* `CobordismSingularities.Structured.Excision.belowBand σ c`: the classes below as a band to push.
* `CobordismSingularities.Structured.Excision.slideBand x u c`: a band with slid classes.
* `CobordismSingularities.Structured.Excision.pushLift σ h c`: the pushed configuration with its
  band.

## Main results

* `CobordismSingularities.Structured.Excision.IsFullPush.isBand_pushLift`: the band.
* `CobordismSingularities.Structured.Excision.IsBand.pushBand_slideBand`: slid and pushed bands.
* `CobordismSingularities.Structured.Excision.pullField_pushLift`, `pullField_slideBand`.
-/

open CategoryTheory Set Canon Canon.Bordism
open CobordismLow.Opens (value)
open CobordismLow.DimensionOne (pullField pullPoint)
open CobordismSingularities.Excision (coordPart RadialMove pushPoint IsPartRestriction
  isPartRestriction_pullField abs_le_abs_toFun belowPoint)

noncomputable section

namespace CobordismSingularities.Structured.Excision

open CobordismLow

variable {n k m : ℕ} {X : ConfigShape n (k + 1)} {K : Fin n → ℕ} {a b : SimplexCategory}

/-- A restriction has one width when the family has it over the times of the restriction. -/
theorem hasCollarWidth_of_restriction {m' : ℕ} {K' : Fin n → ℕ}
    {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    {τ : StructuredFamily (fieldStructure (configType X)) m' K' b}
    {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    {φ : Fin m → Option (Fin m')} (h : IsPartRestriction σ τ u φ) {c : ℝ}
    (key : ∀ (β : Fin m) (z : Point n b.len × ConfigValue X),
      timeParam z.1 ∈ τ.family.intervals.box → codim z.2 ≤ k → z.1.1.1 0 < c →
        (((z.1.1, u z.1.2), z.2) ∈ strata σ β ↔
          ((z.1.1, u z.1.2), z.2) ∈ coneSet (Fin.last k) (strata σ β))) :
    HasCollarWidth τ c := by
  intro γ z hz hzi hzc
  rw [mem_strata_restriction_iff h]
  replace key := fun β ↦ key β z hz hzi hzc
  constructor
  · rintro ⟨-, β, hβ, hzS⟩
    obtain ⟨w, ⟨zS, hS, r, hr, a', ha', rfl⟩, j, e, rE, hE, pt, r', hover, h₁, h₂⟩ :=
      (key β).1 hzS
    simp only [Prod.ext_iff] at h₁
    refine ⟨(((Pi.single (radialCoord (k + 1) (Fin.last k : ℕ)) a' + zS.1.1.1, zS.1.1.2), z.1.2),
      r.addRadial (k + 1)), ⟨((zS.1.1, z.1.2), zS.2),
        (mem_strata_restriction_iff h γ _).2 ⟨?_, β, hβ, ?_⟩, r, hr, a', ha', rfl⟩, j, e, rE, hE,
      pt, r', hover, Prod.ext (Prod.ext h₁.1.1 h₁.1.2) rfl, h₂⟩
    · show (zS.1.1.2, z.1.2) ∈ τ.family.intervals.box
      rw [← h₁.1.2]
      exact hz
    · rw [show ((zS.1.1, u z.1.2), zS.2) = zS from Prod.ext (Prod.ext rfl h₁.2) rfl]
      exact hS
  · rintro ⟨w, ⟨zS, hS, r, hr, a', ha', rfl⟩, j, e, rE, hE, pt, r', hover, h₁, h₂⟩
    obtain ⟨-, β, hβ, hzS⟩ := (mem_strata_restriction_iff h γ zS).1 hS
    refine ⟨hz, β, hβ, (key β).2 ⟨(((Pi.single (radialCoord (k + 1) (Fin.last k : ℕ)) a' +
      zS.1.1.1, zS.1.1.2), u zS.1.2), r.addRadial (k + 1)),
      ⟨((zS.1.1, u zS.1.2), zS.2), hzS, r, hr, a', ha', rfl⟩, j, e, rE, hE, pt, r', hover, ?_,
      h₂⟩⟩
    rw [h₁]

/-- One width passes to restrictions. -/
theorem HasCollarWidth.of_restriction {m' : ℕ} {K' : Fin n → ℕ}
    {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    {τ : StructuredFamily (fieldStructure (configType X)) m' K' b}
    {u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)}
    {φ : Fin m → Option (Fin m')} {c : ℝ} (hc : HasCollarWidth σ c)
    (h : IsPartRestriction σ τ u φ) : HasCollarWidth τ c :=
  hasCollarWidth_of_restriction h fun β _ hz hzi hzc ↦ hc β _ (h.box _ hz) hzi hzc

/-- The classes below of a pullback are those at the points below. -/
theorem belowClass_pullField {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    (u : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) (c : ℝ)
    (p : (pullField u σ).family.total) :
    belowClass (pullField u σ) c p = belowClass σ c (pullPoint u σ.1 p) := by
  let B : Point n a.len := (((belowPoint k p.1).1.1, p.1.1.2), u p.1.2)
  have hiff : belowPoint k p.1 ∈ (pullField u σ).family.total ↔ B ∈ σ.family.total :=
    ⟨fun h ↦ (pullPoint u σ.1 ⟨_, h⟩).2, fun h ↦
      let ⟨β, hβ⟩ := mem_iUnion.1 h
      mem_iUnion.2 ⟨β, hβ⟩⟩
  unfold belowClass
  by_cases h : codim (value σ (pullPoint u σ.1 p)) ≤ k ∧ |coordPart n p.1.1.1 0| < c
  · refine (if_pos h).trans (Eq.trans ?_ (if_pos h).symm)
    by_cases hB : B ∈ σ.family.total
    · refine (dif_pos (hiff.2 hB)).trans (Eq.trans ?_ (dif_pos hB).symm)
      rfl
    · refine (dif_neg (hiff.not.2 hB)).trans (Eq.trans ?_ (dif_neg hB).symm)
      rfl
  · refine (if_neg h).trans (Eq.trans ?_ (if_neg h).symm)
    rfl

/-- The slid classes of a pullback are those at the points below. -/
theorem slideClass_pullField {σ : StructuredFamily (fieldStructure (configType X)) m K a}
    (δ : σ.family.total → Option (StratumValue X (Fin.last k).succ))
    (v : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len))
    (u : Canon.TopologicalSimplex a.len → unitInterval) (c : ℝ)
    (p : (pullField v σ).family.total) :
    slideClass (pullField v σ) (fun q ↦ δ (pullPoint v σ.1 q)) (fun s ↦ u (v s)) c p =
      slideClass σ δ u c (pullPoint v σ.1 p) := by
  have hiff : slidePoint k (fun s ↦ u (v s)) c p.1 ∈ (pullField v σ).family.total ↔
      slidePoint k u c (pullPoint v σ.1 p).1 ∈ σ.family.total :=
    ⟨fun h ↦ (pullPoint v σ.1 ⟨_, h⟩).2, fun h ↦
      let ⟨β, hβ⟩ := mem_iUnion.1 h
      mem_iUnion.2 ⟨β, hβ⟩⟩
  unfold slideClass
  by_cases h : codim (value σ (pullPoint v σ.1 p)) ≤ k ∧
      slidePoint k u c (pullPoint v σ.1 p).1 ∈ σ.family.total
  · refine (dif_pos ⟨h.1, hiff.2 h.2⟩).trans (Eq.trans ?_ (dif_pos h).symm)
    rfl
  · refine (dif_neg fun h' ↦ h ⟨h'.1, hiff.1 h'.2⟩).trans (Eq.trans ?_ (dif_neg h).symm)
    rfl

/-- A configuration with the classes below, as a band to push. -/
def belowBand (σ : StructuredFamily (fieldStructure (configType X)) m K a) (c : ℝ) :
    StructuredFamily (fieldStructure (bandType X)) m K a :=
  bandOver (withRecord σ (belowClass σ c))

/-- A band with its classes slid. -/
def slideBand (x : StructuredFamily (fieldStructure (bandType X)) m K a)
    (u : Canon.TopologicalSimplex a.len → unitInterval) (c : ℝ) :
    StructuredFamily (fieldStructure (bandType X)) m K a :=
  bandOver (withRecord (forgetBand x)
    (slideClass (forgetBand x) (fun p ↦ (value x p).2.2.get) u c))

/-- A fully pushed configuration with the band of the classes below. -/
def pushLift (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    (h : RadialMove (Canon.TopologicalSimplex a.len)) (c : ℝ) :
    StructuredFamily (fieldStructure (bandType X)) m K a :=
  pushBand (belowBand σ c) h

/-- The band to push commutes with pullbacks. -/
theorem pullField_belowBand (σ : StructuredFamily (fieldStructure (configType X)) m K a) (c : ℝ)
    (v : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) :
    pullField v (belowBand σ c) = belowBand (pullField v σ) c :=
  StructuredFamily.eq_of_value_eq rfl fun _ hp _ ↦
    Prod.ext rfl (Prod.ext rfl (congrArg TopDatum.mk (belowClass_pullField v c ⟨_, hp⟩).symm))

/-- The lift commutes with pullbacks. -/
theorem pullField_pushLift (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    (h : RadialMove (Canon.TopologicalSimplex a.len)) (c : ℝ)
    (v : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) :
    pullField v (pushLift σ h c) = pushLift (pullField v σ) (h.pull v) c := by
  rw [pushLift, pushLift, pullField_pushBand, pullField_belowBand]

/-- Slides commute with pullbacks. -/
theorem pullField_slideBand (x : StructuredFamily (fieldStructure (bandType X)) m K a)
    (u : Canon.TopologicalSimplex a.len → unitInterval) (c : ℝ)
    (v : C(Canon.TopologicalSimplex b.len, Canon.TopologicalSimplex a.len)) :
    pullField v (slideBand x u c) = slideBand (pullField v x) (fun s ↦ u (v s)) c :=
  StructuredFamily.eq_of_value_eq rfl fun _ hp _ ↦
    Prod.ext rfl (Prod.ext rfl (congrArg TopDatum.mk
      (slideClass_pullField (fun p ↦ (value x p).2.2.get) v u c ⟨_, hp⟩).symm))

variable {x : StructuredFamily (fieldStructure (bandType X)) m K a}
  {u : Canon.TopologicalSimplex a.len → unitInterval} {c : ℝ}

/-- Without a slide a band is unchanged. -/
theorem IsBand.slideBand_eq_self (hx : IsBand x) (hu : ∀ s, u s = 0) :
    Excision.slideBand x u c = x :=
  StructuredFamily.eq_of_value_eq rfl fun _ hp _ ↦
    Prod.ext rfl (Prod.ext (hx.weight ⟨_, hp⟩).symm
      (congrArg TopDatum.mk (congrFun (slideClass_zero hx.collared hu) ⟨_, hp⟩)))

/-- Slides keep the band. -/
theorem IsBand.slideBand (hx : IsBand x) (hσ : IsConfig (forgetBand x)) (hk : k + 1 ≤ n)
    (hc : HasCollarWidth (forgetBand x) c) (hc₀ : 0 < c) (hc₁ : c ≤ 1) (hu : Continuous u) :
    IsBand (Excision.slideBand x u c) :=
  isBand_withRecord_iff.2 (hx.collared.slide hσ hk hc hc₀ hc₁ hu)

variable {σ : StructuredFamily (fieldStructure (configType X)) m K a}
  {h : RadialMove (Canon.TopologicalSimplex a.len)}

/-- A move of the top radial brings no point nearer to the wall and takes every point beyond half
the width of the top collar out of the band. -/
structure IsFullPush (σ : StructuredFamily (fieldStructure (configType X)) m K a)
    (h : RadialMove (Canon.TopologicalSimplex a.len)) (c : ℝ) : Prop where
  pos : 0 < c
  width : HasCollarWidth σ c
  lt_toFun : ∀ s r, c / 2 ≤ r → 1 < h.toFun s r
  le_toFun : ∀ s r, 0 ≤ r → r ≤ h.toFun s r

/-- **The band.** A fully pushed configuration has the fixed band. -/
theorem IsFullPush.isBand_pushLift (hh : IsFullPush σ h c) (hσ : IsConfig σ) (hk : k + 1 ≤ n) :
    IsBand (pushLift σ h c) := by
  let B := belowBand σ c
  have hle : ∀ s r, 0 ≤ r → h.toFun s r ≤ 1 → r < c := fun s r _ hr' ↦
    lt_of_not_ge fun hge ↦
      absurd (hh.lt_toFun s r ((half_le_self hh.pos.le).trans hge)) (not_lt.2 hr')
  refine ⟨(hσ.isCollared_belowClass hk hh.pos hh.width).push h (fun _ hq ↦ hq)
    (fun β ↦ part_pushBand B h β) (fun p hp ↦ value_pushField σ h p hp)
    hle (fun s r hr hr' ↦ hle s r hr hr'.le)
    (Iio_mem_nhds one_pos)
    (fun p hp hE ↦ ?_) (fun p hp hE ↦ ?_), ?_⟩
  · refine (congrArg (fun v : (bandType X).Value ↦ v.2.2.get) (value_pushBand B h p hp)).trans ?_
    exact if_pos (lt_of_eq_of_lt (h.toFun_abs _ _).symm hE)
  · refine (congrArg (fun v : (bandType X).Value ↦ v.2.2.get) (value_pushBand B h p hp)).trans ?_
    exact if_neg fun hlt ↦ hE (lt_of_eq_of_lt (h.toFun_abs _ _) hlt)
  · rintro ⟨p', hp'⟩
    obtain ⟨q, hq, rfl⟩ := (total_pushBand B h).subset hp'
    show (value (pushBand B h) ⟨pushPoint h q, hp'⟩).2.1 = _
    rw [value_pushBand B h ⟨q, hq⟩ hp']
    have hq' : coordPart n (pushPoint h q).1.1 0 = h.toFun q.2 (q.1.1 (n + 2)) :=
      Function.update_self _ _ _
    have hle' := abs_le_abs_toFun hh.le_toFun q.2 (q.1.1 (n + 2))
    show min (bandWidth q (value σ ⟨q, hq⟩)) (max (1 - |h.toFun q.2 (q.1.1 (n + 2))|) 0) =
      if codim (value (pushBand B h) ⟨_, hp'⟩).1 ≤ k then
        max (1 - |coordPart n (pushPoint h q).1.1 0|) 0 else 0
    rw [hq', value_pushBand B h ⟨q, hq⟩ hp']
    show _ = if codim (value σ ⟨q, hq⟩) ≤ k then _ else _
    unfold bandWidth
    split_ifs
    · refine min_eq_right (max_le_max ?_ le_rfl)
      show 1 - |h.toFun q.2 (q.1.1 (n + 2))| ≤ 1 - |q.1.1 (n + 2)|
      linarith
    · exact min_eq_left (le_max_right _ _)

/-- Bands to push with equal classes wherever the new radial is less than one push alike. -/
theorem pushBand_withRecord_congr
    {δ δ' : σ.family.total → Option (StratumValue X (Fin.last k).succ)}
    (hδ : ∀ p : σ.family.total, |h.toFun p.1.2 (p.1.1.1 (n + 2))| < 1 → δ p = δ' p) :
    pushBand (bandOver (withRecord σ δ)) h = pushBand (bandOver (withRecord σ δ')) h := by
  refine StructuredFamily.eq_of_value_eq rfl fun p hp hp' ↦ ?_
  obtain ⟨q, hq, rfl⟩ := (total_pushBand (bandOver (withRecord σ δ)) h).subset hp
  refine (value_pushBand (bandOver (withRecord σ δ)) h ⟨q, hq⟩ hp).trans
    (Eq.trans ?_ (value_pushBand (bandOver (withRecord σ δ')) h ⟨q, hq⟩ hp').symm)
  refine Prod.ext rfl (Prod.ext rfl (congrArg TopDatum.mk ?_))
  show pushTop _ _ (δ ⟨q, hq⟩) = pushTop _ _ (δ' ⟨q, hq⟩)
  unfold pushTop
  split_ifs with hr
  · rw [hδ ⟨q, hq⟩ hr]
  · rfl

/-- **Slid and pushed bands.** A band slid fully and pushed fully is that of the classes below. -/
theorem IsBand.pushBand_slideBand (hx : IsBand x) (hσ : IsConfig (forgetBand x)) (hk : k + 1 ≤ n)
    (hh : IsFullPush (forgetBand x) h c) (hu : ∀ s, u s = 1) :
    Excision.pushBand (Excision.slideBand x u c) h = pushLift (forgetBand x) h c := by
  refine pushBand_withRecord_congr fun p hp ↦ ?_
  have hr : |coordPart n p.1.1.1 0| < c / 2 := by
    by_contra hge
    have := hh.lt_toFun p.1.2 _ (not_lt.1 hge)
    rw [h.toFun_abs] at this
    exact absurd this (not_lt.2 hp.le)
  by_cases hcod : codim (value (forgetBand x) p) ≤ k
  · exact slideClass_one hx.collared hσ hk hh.width hh.pos hcod (hu _) hr.le
  · exact (dif_neg fun h' ↦ hcod h'.1).trans (if_neg fun h' ↦ hcod h'.1).symm

end CobordismSingularities.Structured.Excision
