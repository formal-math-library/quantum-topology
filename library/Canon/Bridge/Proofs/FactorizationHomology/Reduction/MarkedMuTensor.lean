/-
The shift in the marked surface respects products of discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTensorEast
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTensorMiddle
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTensorWest
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.OuterQuad
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedOverlap
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.ShiftTensor

/-!
# The tensor law of the shift in the marked surface

Shifting two discs in turn and multiplying them is, up to homotopy, multiplying and exchanging them
at the marked point and shifting the product: the isotopies of the east, the middle and the west
agree, and gluing a disc commutes with carrying the other.

* `FactorizationHomology.Bridge.markedMuTensorPaths`: the paths of the tensor law.
-/

universe w

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval Real

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

/-- Three squares and three given homotopies join the two ways round. -/
theorem tensorWays_homotopic {X : Type*} [TopologicalSpace X]
    {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ y₁ y₂ y₃ z₀ z₁ z₂ z₃ u : X}
    {d₁ : Path x₀ x₁} {m₁ : Path x₁ x₂} {i₁ : Path x₂ x₃} {d₂ : Path x₃ x₄} {m₂ : Path x₄ x₅}
    {i₂ : Path x₅ x₆} {o : Path x₆ x₇} {p : Path x₁ y₁} {f : Path y₁ y₂} {g : Path y₂ y₃}
    {p' : Path x₂ y₂} {r : Path y₂ x₄} {r' : Path y₃ x₅} {a : Path x₀ z₀} {b : Path z₀ z₁}
    {d : Path z₁ z₂} {m : Path z₂ z₃} {i : Path z₃ x₇} {d' : Path z₀ u} {b' : Path u z₂}
    {east : Path y₁ u} {west : Path y₃ z₃}
    (h₁ : (m₁.trans p').Homotopic (p.trans f)) (h₂ : (r.trans m₂).Homotopic (g.trans r'))
    (h₃ : (i₁.trans d₂).Homotopic (p'.trans r)) (h₄ : (b.trans d).Homotopic (d'.trans b'))
    (hE : ((d₁.trans p).trans east).Homotopic (a.trans d'))
    (hM : ((f.trans g).trans west).Homotopic (east.trans (b'.trans m)))
    (hW : ((r'.trans i₂).trans o).Homotopic (west.trans i)) :
    ((((d₁.trans m₁).trans i₁)).trans (((d₂.trans m₂).trans i₂).trans o)).Homotopic
      (a.trans (b.trans ((d.trans m).trans i))) := by
  refine Path.Homotopic.Quotient.exact ?_
  replace h₁ := Path.Homotopic.Quotient.eq.2 h₁
  replace h₂ := Path.Homotopic.Quotient.eq.2 h₂
  replace h₃ := Path.Homotopic.Quotient.eq.2 h₃
  replace h₄ := Path.Homotopic.Quotient.eq.2 h₄
  replace hE := Path.Homotopic.Quotient.eq.2 hE
  replace hM := Path.Homotopic.Quotient.eq.2 hM
  replace hW := Path.Homotopic.Quotient.eq.2 hW
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
    at h₁ h₂ h₃ h₄ hE hM hW ⊢
  open Path.Homotopic.Quotient in
  calc _ = (mk d₁).trans ((mk m₁).trans (((mk i₁).trans (mk d₂)).trans
        ((mk m₂).trans ((mk i₂).trans (mk o))))) := by simp only [trans_assoc]
    _ = (mk d₁).trans (((mk m₁).trans (mk p')).trans (((mk r).trans (mk m₂)).trans
        ((mk i₂).trans (mk o)))) := by rw [h₃]; simp only [trans_assoc]
    _ = (mk d₁).trans ((mk p).trans ((mk f).trans ((mk g).trans
        ((mk r').trans ((mk i₂).trans (mk o)))))) := by rw [h₁, h₂]; simp only [trans_assoc]
    _ = (mk d₁).trans ((mk p).trans ((((mk f).trans ((mk g).trans (mk west)))).trans (mk i))) := by
      rw [hW]; simp only [trans_assoc]
    _ = ((mk d₁).trans ((mk p).trans (mk east))).trans ((mk b').trans ((mk m).trans (mk i))) := by
      rw [hM]; simp only [trans_assoc]
    _ = (mk a).trans (((mk d').trans (mk b')).trans ((mk m).trans (mk i))) := by
      rw [hE]; simp only [trans_assoc]
    _ = _ := by rw [← h₄]; simp only [trans_assoc]

variable {S' : Surface.{w + 1} false}

/-- The members of the family of four. -/
abbrev quadFamily (S' : Surface.{w + 1} false) : coveringClass.{w + 1}.Wide :=
  markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane

/-- The components of the marked plane and the two discs, the last one first. -/
def bothInComponent (S' : Surface.{w + 1} false) :
    ∀ i : Fin 4, Fam.Component (quadFamily S').fam
      (markedTriple markedPlane MarkedPointSurface.plane MarkedPointSurface.plane).fam i
  | 0 => Sum.inl PUnit.unit
  | 1 => Sum.inr ⟨(2 : Fin 3), 𝟙 MarkedPointSurface.plane⟩
  | 2 => Sum.inr ⟨(1 : Fin 3), 𝟙 MarkedPointSurface.plane⟩
  | 3 => Sum.inr ⟨(0 : Fin 3), 𝟙 markedPlane⟩

theorem val_add_of_bothIn {i : Fin 4} {j : Fin 3} {f}
    (h : bothInComponent S' i = Sum.inr ⟨j, f⟩) : i.val + j.val = 3 := by
  revert f
  fin_cases i <;> intro f h
  · exact absurd h Sum.inl_ne_inr
  all_goals rw [← (Sigma.mk.inj (Sum.inr.inj h)).1]; rfl

/-- The marked plane beside the two discs, the last one first. -/
def bothIn (S' : Surface.{w + 1} false) : quadFamily S' ⟶
    markedTriple markedPlane MarkedPointSurface.plane MarkedPointSurface.plane :=
  ⟨⟨bothInComponent S', fun _ _ f _ => injective_markedForget_map f,
      fun i i' j f f' hne h h' => absurd (Fin.ext (Nat.add_right_cancel
        ((val_add_of_bothIn h).trans (val_add_of_bothIn h').symm))) hne⟩,
    fun j q hq => by
      fin_cases j
      exacts [⟨(3 : Fin 4), 𝟙 _, rfl, hits_id markedPlane q hq⟩,
        ⟨(2 : Fin 4), 𝟙 _, rfl, hits_id _ q hq⟩, ⟨(1 : Fin 4), 𝟙 _, rfl, hits_id _ q hq⟩]⟩

theorem bothIn_keepFirstTwo :
    bothIn S' ≫ keepFirstTwo markedPlane MarkedPointSurface.plane MarkedPointSurface.plane =
      keepTwo (quadFamily S') (3 : Fin 4) (2 : Fin 4) (show (2 : Fin 4) ≠ 3 by decide) :=
  markedHom_ext fun i => by fin_cases i <;> rfl

theorem bothIn_inertTo :
    bothIn S' ≫ inertTo (markedTriple markedPlane MarkedPointSurface.plane
        MarkedPointSurface.plane) (2 : Fin 3) = inertTo (quadFamily S') (1 : Fin 4) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    exacts [rfl, comp_member_self _, comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _,
      comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _]

theorem keepFirstThree_keepFirstTwo_inertTo :
    keepFirstThree (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ≫
        keepFirstTwo (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane ≫
          inertTo (markedPair (unmarked S') MarkedPointSurface.plane) (1 : Fin 2) =
      inertTo (quadFamily S') (1 : Fin 4) :=
  (congrArg (_ ≫ ·) (keepFirstTwo_inertTo_one _ _ _)).trans (keepFirstThree_inertTo _ _ _ _).2.1

theorem keepFirstThree_keepFirstTwo_inertTo_zero :
    keepFirstThree (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ≫
        keepFirstTwo (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane ≫
          inertTo (markedPair (unmarked S') MarkedPointSurface.plane) (0 : Fin 2) =
      inertTo (quadFamily S') (0 : Fin 4) :=
  (congrArg (_ ≫ ·) (keepFirstTwo_inertTo_zero _ _ _)).trans (keepFirstThree_inertTo _ _ _ _).1

/-! ### One attachment -/

theorem quadFirstDisc_keepFirstTwo (f hf0 g h) :
    quadFirstDisc S' f hf0 g h ≫
        keepFirstTwo (unmarked S') MarkedPointSurface.plane markedPlane =
      keepFirstThree (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ≫
        keepFirstTwo (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane :=
  markedHom_ext fun i => by fin_cases i <;> rfl

theorem quadFirstDisc_inertTo_two (f hf0 g h) (hd hc) :
    quadFirstDisc S' f hf0 g h ≫
        inertTo (markedTriple (unmarked S') MarkedPointSurface.plane markedPlane) (2 : Fin 3) =
      keepTwo (quadFamily S') (3 : Fin 4) (2 : Fin 4) (show (2 : Fin 4) ≠ 3 by decide) ≫
        pairTo (markedEnd f hf0) (discIn g) hd hc :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply]
    fin_cases i
    exacts [comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _,
      comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _,
      (comp_member_self _).trans (comp_pairTo_one _ _ hd hc _ (Category.id_comp _)).symm,
      (comp_member_self _).trans (comp_pairTo_zero _ _ hd hc _ (Category.id_comp _)).symm]

theorem quadHalfDiscs_keepFirstTwo (ha hb h hh hc) :
    quadHalfDiscs S' ha hb h ≫ keepFirstTwo (unmarked S') MarkedPointSurface.plane markedPlane =
      keepFirstThree (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ≫
        joinLast (𝟙 (unmarked S')) (unmarkedFunctor.map ha) (unmarkedFunctor.map hb) h hh hc :=
  markedHom_ext fun i => by
    fin_cases i
    · exact (quadInr_congr (Category.id_comp _)).trans (quadInr_congr (Category.id_comp _)).symm
    · exact (quadInr_congr (Category.comp_id _)).trans (quadInr_congr (Category.id_comp _)).symm
    · exact (quadInr_congr (Category.comp_id _)).trans (quadInr_congr (Category.id_comp _)).symm
    · rfl

theorem quadHalfDiscs_inertTo_two (ha hb h) :
    quadHalfDiscs S' ha hb h ≫
        inertTo (markedTriple (unmarked S') MarkedPointSurface.plane markedPlane) (2 : Fin 3) =
      inertTo (quadFamily S') (3 : Fin 4) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    exacts [comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _,
      comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _,
      comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _, comp_member_self _]

theorem quadHalves_inDisc :
    quadHalfDiscs S' (planeProd IncreasingMap.exp IncreasingMap.id)
          (planeProd negExp IncreasingMap.id) disjoint_halves.symm ≫
        keepLastTwo (unmarked S') MarkedPointSurface.plane markedPlane ≫
          crossHom MarkedPointSurface.plane markedPlane =
      bothIn S' ≫ besideMulHom markedPlane :=
  markedHom_ext fun i => by
    fin_cases i
    · rfl
    all_goals exact quadInr_congr (congrArg Subtype.val
      (((congrArg (_ ≫ ·) (Category.id_comp _)).trans (Category.comp_id _)).trans
        (Category.id_comp _).symm))

variable {S : Surface.{w + 1} false} {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

theorem quadSecondDisc_keepFirstTwo (d : RadialDepth) (g h hd hc hh) :
    quadSecondDisc hr d g h ≫ keepFirstTwo (unmarked S') MarkedPointSurface.plane markedPlane =
      keepFirstThree (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ≫
        joinFirst (unmarkedFunctor.map (radialPush hr d))
          (unmarkedFunctor.map (g ≫ punctureChart hr))
          (𝟙 MarkedPointSurface.plane) hd hc hh :=
  markedHom_ext fun i => by
    fin_cases i
    · exact (quadInr_congr (Category.comp_id _)).trans (quadInr_congr (Category.id_comp _)).symm
    · exact (quadInr_congr (Category.comp_id _)).trans (quadInr_congr (Category.id_comp _)).symm
    · exact (quadInr_congr (Category.id_comp _)).trans (quadInr_congr (Category.id_comp _)).symm
    · rfl

theorem quadSecondDisc_inertTo_two (d : RadialDepth) (g h) :
    quadSecondDisc hr d g h ≫
        inertTo (markedTriple (unmarked S') MarkedPointSurface.plane markedPlane) (2 : Fin 3) =
      inertTo (quadFamily S') (3 : Fin 4) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    exacts [comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _,
      comp_member_ne (show (0 : Fin 3) ≠ 2 by decide) _,
      comp_member_ne (show (1 : Fin 3) ≠ 2 by decide) _, comp_member_self _]

/-! ### Two attachments -/

theorem quadOutStrips_inertTo_zero (t : I) :
    quadOutStrips hr t ≫ inertTo (markedPair (unmarked S') markedPlane) (0 : Fin 2) =
      keepFirstThree (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ≫
        insAssocPath hr t :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply]
    fin_cases i
    · refine (comp_member_self _).trans (quadOne_congr ?_)
      exact (radialPush_collar hr _ _).trans (Category.id_comp _).symm
    · refine (comp_member_self _).trans (quadOne_congr ?_)
      exact (stripOut_eq hr _).trans (Category.id_comp _).symm
    · refine (comp_member_self _).trans (quadOne_congr ?_)
      exact (stripOut_eq hr _).trans (Category.id_comp _).symm
    · exact comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _

theorem quadOutStrips_inertTo_one (t : I) :
    quadOutStrips hr t ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2) =
      inertTo (quadFamily S') (3 : Fin 4) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    exacts [comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _,
      comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _,
      comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _, comp_member_self _]

theorem quadInStrips_inertTo_zero (t : I) :
    quadInStrips S' t ≫ inertTo (markedPair (unmarked S') markedPlane) (0 : Fin 2) =
      inertTo (quadFamily S') (0 : Fin 4) :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply, inertTo_val]
    fin_cases i
    exacts [comp_member_self _, comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _,
      comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _,
      comp_member_ne (show (1 : Fin 2) ≠ 0 by decide) _]

theorem quadInStrips_inertTo_one (t : I) :
    quadInStrips S' t ≫ inertTo (markedPair (unmarked S') markedPlane) (1 : Fin 2) =
      bothIn S' ≫ dotAssocPath t :=
  markedHom_ext fun i => by
    rw [comp_inertTo_apply]
    fin_cases i
    · exact comp_member_ne (show (0 : Fin 2) ≠ 1 by decide) _
    all_goals exact (comp_member_self _).trans (quadOne_congr (Category.id_comp _).symm)

/-! ### The squares -/

theorem quadFirstPath_insBeside (t : I) :
    quadFirstPath S' t ≫ insBeside hr markedPlane =
      quadSecondAttached hr ≫ (dotBesidePath S').symm t := by
  let R := fun (F : quadFamily S' ⟶
      markedTriple (unmarked S') MarkedPointSurface.plane markedPlane)
      (G : markedTriple (unmarked S') MarkedPointSurface.plane markedPlane ⟶
        markedPair (unmarked S') markedPlane) =>
    F ≫ insBeside hr markedPlane = quadSecondAttached hr ≫ G
  have h : ∀ t, R (quadFirstPath S' t)
      (((dotPushBeside (unmarked S')).trans (dotSpreadBeside (unmarked S'))) t) := by
    refine trans_rel R (fun s => ?_) fun s => ?_
    · exact (quadFirstDisc_outBeside hr _ _ _ _ (inSeparated_attachSector.radial
          (isInward_range_planeProd (squeeze_of_nonpos le_rfl) rfl) _
          fun _ _ h => mix_id_lt s squeeze_lt_innerRadial h) _ _).trans
        (quadSecondDisc_inBeside hr _ _ _ _ _ _ _).symm
    · exact (quadFirstDisc_outBeside hr _ _ _ _
          (inSeparated_radial _ squeeze_lt_innerRadial _ _) _ _).trans
        (quadSecondDisc_inBeside hr _ _ _ _ _ _ _).symm
  have e : (dotBesidePath S').symm t =
      ((dotPushBeside (unmarked S')).trans (dotSpreadBeside (unmarked S'))) t := by
    simp only [dotBesidePath, Path.cast_coe, Path.symm_apply, Function.comp_apply,
      unitInterval.symm_symm]
  rw [e]
  exact h t

theorem quadFirstGlued_insBesidePath (s : I) :
    quadFirstGlued S' ≫ insBesidePath hr s =
      quadSecondPath hr s ≫ inDiscGlue attachSector := by
  refine Eq.trans ?_ (congrArg (quadSecondPath hr s ≫ ·)
    (discBeside_glueInBesideSurface S' attachSector)).symm
  exact (quadFirstDisc_outBeside hr _ _ _ _ _ _ (outSeparated_insPath s)).trans
    (quadSecondDisc_inBeside hr _ _ _ _ _ _ _).symm

theorem quadAttached_meet :
    quadFirstAttached S' ≫ insBeside hr markedPlane =
      quadSecondAttached hr ≫ dotBeside (unmarked S') :=
  (quadFirstDisc_outBeside hr _ _ _ _ _ _ _).trans
    (quadSecondDisc_inBeside hr _ _ _ _ _ _ _).symm

/-- The middle of the shift from the glued disc at the marked point. -/
abbrev shiftStart : Path (muGlue hr (dotBeside (unmarked S')))
    (muGlue hr (inDiscGlue attachSector)) :=
  (dotBesidePath S').symm.map (muGlue hr).continuous

/-- The end of the shift at the attached disc at the puncture. -/
abbrev shiftEnd : Path (muGlue hr (outDiscGlue hr westAttach))
    (muGlue hr (insBeside hr markedPlane)) :=
  (insBesidePath hr).map (muGlue hr).continuous

theorem quadAttached_meet_glue :
    quadSecondAttached hr ≫ muGlue hr (dotBeside (unmarked S')) =
      quadFirstAttached S' ≫ muGlue hr (insBeside hr markedPlane) :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ glueMu hr) (quadAttached_meet hr).symm).trans (Category.assoc _ _ _))

/-- A glued disc carried commutes with gluing the other. -/
theorem meet_homotopic :
    ((pathPrecomp coveringClass.continuous_comp (quadFirstAttached S') (shiftEnd hr) rfl rfl).trans
      (pathPrecomp coveringClass.continuous_comp (quadSecondAttached hr) (shiftStart hr)
        (quadAttached_meet_glue hr) rfl)).Homotopic
    ((pathPostcomp coveringClass.continuous_comp (quadFirstPath S')
        (muGlue hr (outDiscGlue hr westAttach)) rfl rfl).trans
      (pathPostcomp coveringClass.continuous_comp (quadSecondPath hr)
        (muGlue hr (inDiscGlue attachSector)) (quadFirstGlued_out hr).symm rfl)) := by
  refine (Canon.trans_homotopic_trans_of_square
    ⟨fun p : I × I => quadFirstPath S' p.1 ≫ muGlue hr (insBesidePath hr p.2),
      (coveringClass.continuous_comp _ _ _).comp
        (((quadFirstPath S').continuous.comp continuous_fst).prodMk
          ((muGlue hr).continuous.comp ((insBesidePath hr).continuous.comp continuous_snd)))⟩
    _ _ _ _ (fun t => ?_) (fun t => ?_) (fun s => ?_) fun s => ?_).symm
  · exact congrArg (fun G => quadFirstPath S' t ≫ muGlue hr G) (insBesidePath hr).source.symm
  · refine Eq.trans ?_ (congrArg (fun G => quadFirstPath S' t ≫ muGlue hr G)
      (insBesidePath hr).target.symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ glueMu hr) (quadFirstPath_insBeside hr t).symm).trans (Category.assoc _ _ _))
  · exact congrArg (fun F => F ≫ muGlue hr (insBesidePath hr s)) (quadFirstPath S').source.symm
  · refine Eq.trans ?_ (congrArg (fun F => F ≫ muGlue hr (insBesidePath hr s))
      (quadFirstPath S').target.symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ glueMu hr) (quadFirstGlued_insBesidePath hr s).symm).trans
        (Category.assoc _ _ _))

theorem muQuad_tensorWays :
    (((((pathPrecomp coveringClass.continuous_comp (quadFirstAttached S') (shiftStart hr) rfl
              rfl).trans
          (pathPrecomp coveringClass.continuous_comp (quadFirstAttached S') (shiftMiddle hr) rfl
            rfl)).trans
        (pathPrecomp coveringClass.continuous_comp (quadFirstAttached S') (shiftEnd hr) rfl
          rfl))).trans
      ((((pathPrecomp coveringClass.continuous_comp (quadSecondAttached hr) (shiftStart hr)
              (quadAttached_meet_glue hr) rfl).trans
          (pathPrecomp coveringClass.continuous_comp (quadSecondAttached hr) (shiftMiddle hr) rfl
            rfl)).trans
        (pathPrecomp coveringClass.continuous_comp (quadSecondAttached hr) (shiftEnd hr) rfl
          rfl)).trans
        (pathPostcomp coveringClass.continuous_comp (quadOutAssocPath hr) (glueMu hr)
          (Category.assoc _ _ _) (Category.assoc _ _ _)))).Homotopic
    ((pathPostcomp coveringClass.continuous_comp (quadInAssocPath S') (glueMu hr)
        (Category.assoc _ _ _) (Category.assoc _ _ _)).trans
      ((pathPostcomp coveringClass.continuous_comp (quadTurnPath S')
          (muGlue hr (dotBeside (unmarked S'))) rfl rfl).trans
        (((pathPrecomp coveringClass.continuous_comp
              (quadHalfDiscs S' (planeProd negExp IncreasingMap.id)
                (planeProd IncreasingMap.exp IncreasingMap.id) disjoint_halves) (shiftStart hr)
              rfl rfl).trans
          (pathPrecomp coveringClass.continuous_comp
            (quadHalfDiscs S' (planeProd negExp IncreasingMap.id)
              (planeProd IncreasingMap.exp IncreasingMap.id) disjoint_halves) (shiftMiddle hr)
            rfl rfl)).trans
          (pathPrecomp coveringClass.continuous_comp
            (quadHalfDiscs S' (planeProd negExp IncreasingMap.id)
              (planeProd IncreasingMap.exp IncreasingMap.id) disjoint_halves) (shiftEnd hr)
            rfl rfl)))) := by
  refine tensorWays_homotopic (p := pathPostcomp coveringClass.continuous_comp (quadFirstPath S')
      (muGlue hr (inDiscGlue attachSector)) rfl rfl)
    (f := pathPrecomp coveringClass.continuous_comp (quadFirstGlued S') (shiftMiddle hr) rfl rfl)
    (g := pathPrecomp coveringClass.continuous_comp (quadSecondGlued hr) (shiftMiddle hr)
      (quadFirstGlued_out hr).symm rfl)
    (r' := pathPostcomp coveringClass.continuous_comp (quadSecondPath hr)
      (muGlue hr (outDiscGlue hr westAttach)) rfl rfl)
    ?_ ?_ (meet_homotopic hr) ?_ (tensorEast_homotopic hr) (tensorMiddle_homotopic hr)
    (tensorWest_homotopic hr)
  · exact (homotopic_image_interchange (coveringClass.continuous_comp _ _ _)
      (Path.Homotopic.refl (quadFirstPath S')) (shiftMiddle hr) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun _ => rfl).symm
  · exact homotopic_image_interchange (coveringClass.continuous_comp _ _ _)
      (Path.Homotopic.refl (quadSecondPath hr)) (shiftMiddle hr) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun _ => rfl
  · exact homotopic_image_interchange (coveringClass.continuous_comp _ _ _)
      (Path.Homotopic.refl (quadTurnPath S')) (shiftStart hr) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) fun _ => rfl

theorem shiftPath_precomp {X : coveringClass.{w + 1}.Wide}
    (F : X ⟶ markedTriple (unmarked S') MarkedPointSurface.plane markedPlane) {a b a' x y b' :
      X ⟶ markedOne (ofChart e)} (w₁ w₂) (u₁ u₂ u₃ u₄ u₅ u₆) (t : I) :
    (pathPrecomp coveringClass.continuous_comp F (muShiftPath hr) w₁ w₂ : Path a b) t =
      (((pathPrecomp coveringClass.continuous_comp F (shiftStart hr) u₁ u₂ : Path a' x).trans
        (pathPrecomp coveringClass.continuous_comp F (shiftMiddle hr) u₃ u₄ : Path x y)).trans
          (pathPrecomp coveringClass.continuous_comp F (shiftEnd hr) u₅ u₆ : Path y b')) t := by
  let R := fun (G : markedTriple (unmarked S') MarkedPointSurface.plane markedPlane ⟶
    markedOne (ofChart e)) (H : X ⟶ markedOne (ofChart e)) => F ≫ G = H
  exact trans_rel R (trans_rel R (fun _ => rfl) fun _ => rfl) (fun _ => rfl) t

variable {k : Type w} [Field k] {𝔾 : (Mkd2Op.{w + 1}).1 ⟶ PrTensor.PrOp.{w} k}
  (h : 𝔾 ≫ PrTensor.PrOp.proj k = (Mkd2Op.{w + 1}).2)
  (hG : IsSymMonFunctor (Mkd2Op.{w + 1}).2 (PrTensor.PrOp.proj k) 𝔾)

/-- **The shift in the marked surface respects products**: the paths of its tensor law. -/
def markedMuTensorPaths : (markedMuSite hr h hG planesBraidPath).TensorPaths where
  quad := ⟨quadFamily S', trivial⟩
  spread := outerQuadPairing (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane
    markedPlane h hG
  discB := keepTwo (quadFamily S') (3 : Fin 4) (2 : Fin 4) (show (2 : Fin 4) ≠ 3 by decide)
  discB_fst := keepTwo_inertTo_zero (quadFamily S') _ _ _
  discB_snd := (keepTwo_inertTo_one (quadFamily S') _ _ _).trans
    (keepFirstThree_inertTo _ _ _ _).2.2.symm
  first := quadFirstAttached S'
  first_fst := quadFirstDisc_keepFirstTwo _ _ _ _
  first_snd := quadFirstDisc_inertTo_two _ _ _ _
    (disjoint_markedEnd_discIn _ inSeparated_attachSector)
    fun _ hq => Or.inl ⟨ModelDisk.ofPlane 0,
      (toContinuousMap_planeProd_zero (squeeze_of_nonpos le_rfl) rfl).trans
        (Finset.mem_singleton.1 hq).symm⟩
  second := quadSecondAttached hr
  second_fst := quadSecondDisc_keepFirstTwo hr _ _ _
    (disjoint_radialPush_chart hr outSeparated_westAttach)
    (fun _ hq => absurd hq (Finset.notMem_empty _)) (hits_id _)
  second_snd := quadSecondDisc_inertTo_two hr _ _ _
  product := quadHalfDiscs S' (planeProd negExp IncreasingMap.id)
    (planeProd IncreasingMap.exp IncreasingMap.id) disjoint_halves
  product_fst := quadHalfDiscs_keepFirstTwo _ _ _ (hits_id _)
    fun _ hq => absurd hq (Finset.notMem_empty _)
  product_snd := quadHalfDiscs_inertTo_two _ _ _
  twoIn := bothIn S'
  twoIn_fst := bothIn_keepFirstTwo
  twoIn_snd := bothIn_inertTo.trans keepFirstThree_keepFirstTwo_inertTo.symm
  meet := quadAttached_meet hr
  outAssoc := quadOutAssocPath hr
  outAssoc_fst := quadOutStrips_inertTo_zero hr
  outAssoc_snd := quadOutStrips_inertTo_one hr
  mid := quadHalfDiscs S' (planeProd IncreasingMap.exp IncreasingMap.id)
    (planeProd negExp IncreasingMap.id) disjoint_halves.symm ≫ dotBeside (unmarked S')
  inAssoc := quadInAssocPath S'
  inAssoc_fst t := (quadInStrips_inertTo_zero t).trans keepFirstThree_keepFirstTwo_inertTo_zero.symm
  inAssoc_snd := quadInStrips_inertTo_one
  braidLift := pathPostcomp coveringClass.continuous_comp (quadTurnPath S')
    (keepLastTwo (unmarked S') MarkedPointSurface.plane markedPlane ≫
      crossHom MarkedPointSurface.plane markedPlane) quadHalves_inDisc rfl
  braidLift_fst t := (Category.assoc _ _ _).trans ((congrArg (quadTurned S' t ≫ ·)
    (markedMuSite hr h hG planesBraidPath).inDisc_fst).trans (quadHalfDiscs_inertTo_two _ _ _))
  braidLift_snd t := by
    refine (Category.assoc _ _ _).trans ((congrArg (quadTurned S' t ≫ ·)
      (markedMuSite hr h hG planesBraidPath).inDisc_snd).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (quadHalfDiscs_keepFirstTwo _ _ _ (hits_id _)
        fun _ hq => absurd hq (Finset.notMem_empty _))).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (joinLast_inertTo_one _ _ _ _ _ (disjoint_planeTurned disjoint_halves _)
        fun _ hq => absurd hq (Finset.notMem_empty _)))
  inBraid := pathPostcomp coveringClass.continuous_comp (quadTurnPath S')
    (dotBeside (unmarked S')) rfl rfl
  inBraid_fst t := by
    refine (Category.assoc _ _ _).trans ((congrArg (quadTurned S' t ≫ ·)
      (markedMuSite hr h hG planesBraidPath).inMap_fst).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (quadHalfDiscs_keepFirstTwo _ _ _ (hits_id _)
        fun _ hq => absurd hq (Finset.notMem_empty _))).trans ?_)
    refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (joinLast_inertTo_zero _ _ _ _ _))).trans
      ?_
    exact (keepFirstThree_inertTo _ _ _ _).1.trans keepFirstThree_keepFirstTwo_inertTo_zero.symm
  inBraid_snd t := (Category.assoc _ _ _).trans
    ((congrArg (quadTurned S' t ≫ ·)
      (markedMuSite hr h hG planesBraidPath).inMap_snd).trans (Category.assoc _ _ _).symm)
  homotopic :=
    homotopic_of_image continuous_id (muQuad_tensorWays hr)
      (trans_rel (fun a b => a = b)
        (fun t => shiftPath_precomp hr _ _ _ _ _ _ _ _ _ t)
        (trans_rel (fun a b => a = b)
          (fun t => shiftPath_precomp hr _ _ _ _ _ _ _ _ _ t) fun _ => rfl))
      (trans_rel (fun a b => a = b) (fun _ => rfl)
        (trans_rel (fun a b => a = b)
          (fun t => Category.assoc (quadTurned S' t) (dotBeside (unmarked S')) (glueMu hr))
          fun t => shiftPath_precomp hr _ _ _ _ _ _ _ _ _ t))

end FactorizationHomology.Bridge

end
