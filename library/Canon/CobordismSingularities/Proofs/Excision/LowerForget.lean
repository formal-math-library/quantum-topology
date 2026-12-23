import Canon.CobordismSingularities.Proofs.Excision.BandForget
import Canon.CobordismSingularities.Proofs.Excision.BandPush
import Canon.CobordismSingularities.Proofs.Excision.Export
import Canon.CobordismSingularities.Proofs.Excision.LowerWide
import Canon.CobordismSingularities.Proofs.Excision.BandCollar

/-!
# Forgetting the band without the deepest stratum

A push of the top radial moves the configurations above a distance from the wall, with their band,
above the distance one, and never brings a point nearer to the wall.  So the steps of the chains
of distances are local, with and without bands.  Above the distance one forgetting the band is an
isomorphism, so it is an equivalence on all configurations without the deepest stratum.

## Main definitions

* `CobordismSingularities.Excision.awayPush j u`: the push clearing the distance `1 / (j + 1)`.

## Main results

* `CobordismSingularities.Excision.isWeakEquivalence_aboveIn_le`: levels deform to the first.
* `CobordismSingularities.Excision.isEquivFor_forget_lower`: forgetting the band without the
  deepest stratum is an equivalence.
* `CobordismSingularities.Excision.lowerBand_eq`: this is the lower part of the band.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Canon Canon.Bordism HigherCat
open CobordismLow.Opens (fieldBord value)
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities.Excision

open CobordismLow

section Push

variable {n : ℕ} {P P' : Type} [TopologicalSpace P] [TopologicalSpace P']

/-- The push by an amount which, when full, clears the distance `1 / (j + 1)` from `0`. -/
def awayPush (j : ℕ) (u : C(P, unitInterval)) : Push P where
  amount := ⟨fun s ↦ u s, continuous_subtype_val.comp u.continuous⟩
  scale := ContinuousMap.const _ ((j : ℝ) + 2)
  amount_mem s := (u s).2
  scale_nonneg _ := show (0 : ℝ) ≤ (j : ℝ) + 2 by positivity

/-- Pushes commute with maps of parameters. -/
theorem radial_awayPush_pull (j : ℕ) (u : C(P, unitInterval)) (v : C(P', P)) :
    (awayPush j u).radial.pull v = (awayPush j (u.comp v)).radial :=
  rfl

/-- Without an amount there is no shift. -/
theorem shift_awayPush_of_zero (j : ℕ) (u : C(P, unitInterval)) (h : ∀ s, (u s : ℝ) = 0)
    (q : ℝ × P) : (awayPush j u).radial.shift q = 0 := by
  simp [Push.radial, awayPush, h]

/-- A full push takes the distances above `1 / (j + 1)` above `1`. -/
theorem one_lt_abs_toFun_awayPush {j : ℕ} {u : C(P, unitInterval)} {s : P} (hu : (u s : ℝ) = 1)
    {r : ℝ} (hr : 1 / ((j : ℝ) + 1) < |r|) : 1 < |(awayPush j u).radial.toFun s r| := by
  rw [← RadialMove.toFun_abs]
  have h₀ : (1 : ℝ) < |r| * ((j : ℝ) + 1) := (div_lt_iff₀ (by positivity)).1 hr
  have h₁ : pushProfile (((j : ℝ) + 2) * |r|) = 1 :=
    pushProfile_eq_one (by nlinarith [abs_nonneg r])
  have h₂ : (0 : ℝ) < |r| := lt_trans (by positivity) hr
  simp only [RadialMove.toFun, Push.radial, awayPush, ContinuousMap.coe_mk,
    ContinuousMap.const_apply, hu, h₁]
  linarith

/-- A push keeps the points above a distance. -/
theorem lt_abs_toFun_awayPush {c : ℝ} {l j : ℕ} {u : C(TopologicalSimplex l, unitInterval)}
    {s : TopologicalSimplex l} {r : ℝ} (hr : c < |r|) :
    c < |(awayPush j u).radial.toFun s r| :=
  hr.trans_le (abs_le_abs_toFun (fun s _ h ↦ (awayPush j u).le_toFun s h) s r)

end Push

section Steps

variable {n : ℕ} {D : FieldType n} {Z : Local.Sub (fieldBord D)}

/-- **A level deforms to the first.** When pushes act naturally on a class, moving the points and
doing nothing without a shift, each level of the chain of distances of the class deforms to the
first one. -/
theorem isWeakEquivalence_aboveIn_le (hZ : IsExcisionClass Z)
    (op : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ}, ((fieldBord D).obj d).obj L →
      RadialMove (TopologicalSimplex L.unop.len) → ((fieldBord D).obj d).obj L)
    (hmem : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} {x : ((fieldBord D).obj d).obj L}
      (g : RadialMove (TopologicalSimplex L.unop.len)), (∀ s r, 0 ≤ r → r ≤ g.toFun s r) →
      Z.Mem x → Z.Mem (op x g))
    (htotal : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} (x : ((fieldBord D).obj d).obj L)
      (g : RadialMove (TopologicalSimplex L.unop.len)),
      (StructuredFamily.family (op x g : StructuredFamily (fieldStructure D) _ _ _)).total =
        pushPoint g ''
          (StructuredFamily.family (x : StructuredFamily (fieldStructure D) _ _ _)).total)
    (hnat : ∀ {d : Local.Index n} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
      (x : ((fieldBord D).obj d).obj L) (g : RadialMove (TopologicalSimplex L.unop.len)),
      ((fieldBord D).obj d).map f (op x g) =
        op (((fieldBord D).obj d).map f x) (g.pull (TopologicalSimplex.map f.unop)))
    (hid : ∀ {d : Local.Index n} {L : SimplexCategoryᵒᵖ} {x : ((fieldBord D).obj d).obj L}
      (g : RadialMove (TopologicalSimplex L.unop.len)), (∀ q, g.shift q = 0) → Z.Mem x →
      op x g = x)
    {j : ℕ} (hle : aboveIn Z 0 ≤ aboveIn Z j) (d : Local.Index n) :
    HigherCat.IsWeakEquivalence ((Local.Sub.homOfLE hle).app d) := by
  let A : (((fieldBord D).obj d : SSet.{0})).Subcomplex := (aboveIn Z 0).set d
  let B : (((fieldBord D).obj d : SSet.{0})).Subcomplex := (aboveIn Z j).set d
  have : SSet.KanComplex (A : SSet.{0}) := (hZ.aboveIn 0).kanComplex d
  have : SSet.KanComplex (B : SSet.{0}) := (hZ.aboveIn j).kanComplex d
  have hkeep : ∀ (i : ℕ) {L : SimplexCategoryᵒᵖ} {x : ((fieldBord D).obj d).obj L}
      (u : C(TopologicalSimplex L.unop.len, unitInterval)), (aboveIn Z i).Mem x →
      (aboveIn Z i).Mem (op x (awayPush j u).radial) := fun i L x u hx ↦ by
    refine ⟨mem_aboveSub.2 fun p ↦ ?_,
      hmem _ (fun s _ h ↦ (awayPush j u).le_toFun s h) hx.2⟩
    obtain ⟨q, hq, hpq⟩ := (htotal x (awayPush j u).radial).subset p.2
    rw [← hpq]
    simpa [coordPart, pushPoint] using
      lt_abs_toFun_awayPush (j := j) (u := u) (s := q.2) (mem_aboveSub.1 hx.1 ⟨q, hq⟩)
  refine (HigherCat.Bridge.isWeakEquivalence_iff _).1 <|
    Canon.isWeakEquivalence_homOfLe_of_deformations (A := A) (B := B)
    (fun _ σ hσ ↦ hle σ hσ) fun l t ↦ ?_
  let F : (B : SSet.{0}) ⊗ Δ[1] ⟶ (B : SSet.{0}) :=
    { app := fun L ↦ ↾fun w ↦
        ⟨op w.1.1 (awayPush j (edgeParam w.2)).radial, hkeep j _ w.1.2⟩
      naturality := fun L L' f ↦ ConcreteCategory.hom_ext _ _ fun w ↦ Subtype.ext <| by
        refine Eq.trans ?_ (hnat f w.1.1 (awayPush j (edgeParam w.2)).radial).symm
        show op (((fieldBord D).obj d).map f w.1.1) (awayPush j (edgeParam _)).radial = _
        rw [radial_awayPush_pull, ← edgeParam_map]
        rfl }
  refine ⟨F, ?_, fun L z hz ↦ hkeep 0 _ hz,
    mem_aboveSub.2 fun p ↦ ?_, hmem _ (fun s _ h ↦ (awayPush j _).le_toFun s h) t.2.2⟩
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext ?_
    exact hid _ (shift_awayPush_of_zero j _ fun s ↦ edgeParam_ι₀ z s) z.2.2
  · obtain ⟨q, hq, hpq⟩ := (htotal t.1 _).subset p.2
    rw [← hpq]
    have h : 1 < |(awayPush j (edgeParam ((SSet.ι₁ : (B : SSet.{0}) ⟶ _).app
        (Opposite.op ⦋l⦌) t).2)).radial.toFun q.2 (q.1.1 (n + 2))| :=
      one_lt_abs_toFun_awayPush (edgeParam_ι₁ t q.2)
        (by simpa [coordPart] using mem_aboveSub.1 t.2.1 ⟨q, hq⟩)
    simp only [coordPart, pushPoint, Nat.add_zero, Function.update_self]
    norm_num
    exact h

/-- The steps of the chain of distances are local when each level deforms to the first. -/
theorem isLocal_aboveIn_le_succ (h : ∀ j (hle : aboveIn Z 0 ≤ aboveIn Z j),
    Local.IsLocal (Local.Sub.homOfLE hle)) (j : ℕ) :
    Local.IsLocal (Local.Sub.homOfLE (aboveIn_le_succ Z j)) := by
  have h₀ : ∀ i, aboveIn Z 0 ≤ aboveIn Z i := fun i _ _ x hx ↦
    ⟨aboveSub_mono D (Nat.zero_le i) x hx.1, hx.2⟩
  refine (h j (h₀ j)).of_comp_left ?_
  rw [Local.Sub.homOfLE_comp]
  exact h (j + 1) _

end Steps

variable {n k : ℕ} (X : SingularityShape n (k + 1)) (hk : k + 1 ≤ n)

include hk in
/-- The steps without bands are local. -/
theorem isLocal_aboveIn_lower_le_succ (j : ℕ) :
    Local.IsLocal (Local.Sub.homOfLE (aboveIn_le_succ (lowerSub X) j)) := by
  refine isLocal_aboveIn_le_succ (fun i hle ↦ Local.isLocal_of_levelwise fun d ↦
    isWeakEquivalence_aboveIn_le (isExcisionClass_lowerSub X)
      (fun x g ↦ pushField (x : StructuredFamily (fieldStructure (configType X)) _ _ _) g)
      (fun {d L x} g _ hx ↦ ⟨IsConfig.pushField hk hx.1 g, fun p ↦ ?_⟩)
      (fun x g ↦ total_pushField _ g) (fun {d L L'} f x g ↦ ?_)
      (fun g hg _ ↦ pushField_eq_self _ g hg) hle d) j
  · obtain ⟨q, hq, hpq⟩ := (total_pushField
      (x : StructuredFamily (fieldStructure (configType X)) _ _ _) g).subset p.2
    obtain ⟨p', hp'⟩ := p
    obtain rfl : pushPoint g q = p' := hpq
    exact (congrArg codim (value_pushField
      (x : StructuredFamily (fieldStructure (configType X)) _ _ _) g ⟨q, hq⟩ hp')).trans_le
      (hx.2 ⟨q, hq⟩)
  · exact ((Stage.fieldPullbacks (configType X)).pull_map f.unop _).symm.trans <|
      (pullField_pushField (x : StructuredFamily (fieldStructure (configType X)) _ _ _) g
        (TopologicalSimplex.map f.unop)).trans <|
      congrArg (fun y : StructuredFamily (fieldStructure (configType X)) _ _ _ ↦
        pushField y (g.pull (TopologicalSimplex.map f.unop)))
        ((Stage.fieldPullbacks (configType X)).pull_map f.unop x)

include hk in
/-- The steps with bands are local. -/
theorem isLocal_aboveIn_lowerBand_le_succ (j : ℕ) :
    Local.IsLocal (Local.Sub.homOfLE (aboveIn_le_succ (lowerBandSub X) j)) := by
  refine isLocal_aboveIn_le_succ (fun i hle ↦ Local.isLocal_of_levelwise fun d ↦
    isWeakEquivalence_aboveIn_le (isExcisionClass_lowerBandSub X)
      (fun x g ↦ pushBand (x : StructuredFamily (fieldStructure (bandType X)) _ _ _) g)
      (fun {d L x} g hg hx ↦ ?_) (fun x g ↦ total_pushBand _ g) (fun {d L L'} f x g ↦ ?_)
      (fun g hg hx ↦ (IsBand.of_atParam (mem_memberSub.1 hx.1)).pushBand_eq_self hg) hle d) j
  · refine ⟨mem_memberSub.2 fun s ↦ ?_, IsConfig.pushField hk hx.2.1 g, fun p ↦ ?_⟩
    · rw [show Generic.atParam (pushBand (x : StructuredFamily (fieldStructure (bandType X)) _ _ _)
        g) s = pushBand (Generic.atParam
          (x : StructuredFamily (fieldStructure (bandType X)) _ _ _) s)
          (g.pull (ContinuousMap.const _ s)) from pullField_pushBand _ g _]
      exact (mem_memberSub.1 hx.1 s).pushBand fun _ r hr ↦ hg s r hr
    obtain ⟨q, hq, hpq⟩ := (total_pushBand
      (x : StructuredFamily (fieldStructure (bandType X)) _ _ _) g).subset p.2
    obtain ⟨p', hp'⟩ := p
    obtain rfl : pushPoint g q = p' := hpq
    exact (congrArg (fun v : BandValue X ↦ codim v.1) (value_pushBand
      (x : StructuredFamily (fieldStructure (bandType X)) _ _ _) g ⟨q, hq⟩ hp')).trans_le
      (hx.2.2 ⟨q, hq⟩)
  · exact ((Stage.fieldPullbacks (bandType X)).pull_map f.unop _).symm.trans <|
      (pullField_pushBand (x : StructuredFamily (fieldStructure (bandType X)) _ _ _) g
        (TopologicalSimplex.map f.unop)).trans <|
      congrArg (fun y : StructuredFamily (fieldStructure (bandType X)) _ _ _ ↦
        pushBand y (g.pull (TopologicalSimplex.map f.unop)))
        ((Stage.fieldPullbacks (bandType X)).pull_map f.unop x)

include hk in
/-- **Forgetting the band without the deepest stratum.** It is an equivalence for a target. -/
theorem isEquivFor_forget_lower {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : Local.IsTarget C) :
    IsEquivFor C (Local.Sub.restrictMap (forgetWeight (configType X) (BandWeight X))
      (lowerBandSub X) (lowerSub X) (mapsInto_forget_lower X)) := by
  have hband : Local.IsLocal
      (Local.Sub.homOfLE
        (Local.Sub.inter_le_right (aboveSub (bandType X) 0) (lowerBandSub X))) := by
    refine isLocal_above_zero_le (isExcisionClass_lowerBandSub X)
      (isLocal_aboveIn_lowerBand_le_succ X hk) fun {d L x} h ↦ ?_
    obtain ⟨j, hj⟩ := exists_above_halve X (x :=
      ((forgetWeight (configType X) (BandWeight X)).app d).app L x) h.2
    exact ⟨j, hj⟩
  have hlow : Local.IsLocal
      (Local.Sub.homOfLE (Local.Sub.inter_le_right (aboveSub (configType X) 0) (lowerSub X))) :=
    isLocal_above_zero_le (isExcisionClass_lowerSub X) (isLocal_aboveIn_lower_le_succ X hk)
      fun h ↦ exists_above_halve X h
  have := isIso_forget_wide X
  refine IsEquivFor.of_comp_left (.of_isLocal hband hC) ?_
  exact (Local.Sub.homOfLE_restrictMap _ (mapsInto_forget_wide X) (mapsInto_forget_lower X) _
    (Local.Sub.inter_le_right (aboveSub (configType X) 0) (lowerSub X))).symm ▸
    IsEquivFor.of_isLocal ((Local.isLocal_of_isIso (Local.Sub.restrictMap
      (forgetWeight (configType X) (BandWeight X)) (aboveIn (lowerBandSub X) 0)
      (aboveIn (lowerSub X) 0) (mapsInto_forget_wide X))).comp hlow) hC

/-- With a band, the configurations without the deepest stratum are the lower part of the band. -/
theorem lowerBand_eq : lowerBand X = lowerBandSub X :=
  Local.Sub.ext fun {_ _} _ ↦ ⟨fun h ↦ ⟨h.2.1, h.2.2, fun p ↦ (h.1 p).1⟩,
    fun h ↦ ⟨fun p ↦ ⟨h.2.2 p, coord_ne_zero_of_collar h.2 p⟩, h.1, h.2.1⟩⟩

include hk in
/-- **Forgetting the band on its lower part** is an equivalence for a target. -/
theorem isEquivFor_forget_lowerBand {C : HigherCat.SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : Local.IsTarget C) (h : Local.Sub.MapsInto (forgetWeight (configType X) (BandWeight X))
      (lowerBand X) (lowerSub X)) :
    IsEquivFor C (Local.Sub.restrictMap (forgetWeight (configType X) (BandWeight X))
      (lowerBand X) (lowerSub X) h) := by
  revert h
  rw [lowerBand_eq]
  exact fun _ ↦ isEquivFor_forget_lower X hk hC

end CobordismSingularities.Excision
