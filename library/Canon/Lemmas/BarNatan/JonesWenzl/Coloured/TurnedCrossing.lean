/-
The brackets of crossings and of cabled crossings turned by quarter turns.
-/
import Canon.Khovanov.ColouredTangle
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.TurnedHoles

/-!
# Turned crossings

Turning the numbering of the four points of a crossing by an odd number of places exchanges the
two strands, so the turned bracket is that of the crossing with the other strand on top.  The grid
of a cabled crossing is symmetric under quarter turns, so the same holds for it.

## Main definitions and results

* `BarNatan.turnPoints`: a rotation by `ρ` quarters of a circle with `4 * m` points.
* `BarNatan.nonempty_turnedRadial_crossingBracket`: a turned crossing.
* `BarNatan.nonempty_turnedRadial_cabledCrossing`: a turned cabled crossing.
-/

open CategoryTheory

noncomputable section

namespace BarNatan

/-! ### Complexes in two degrees -/

section Double

variable {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D]

/-- A functor applied to a complex in two degrees gives the complex of an isomorphic arrow. -/
theorem nonempty_mapSummands_double (F : C ⥤ D) [F.Additive] {X₀ X₁ : C} {Y₀ Y₁ : D}
    (g : X₀ ⟶ X₁) (g' : Y₀ ⟶ Y₁) (θ₀ : F.obj X₀ ≅ Y₀) (θ₁ : F.obj X₁ ≅ Y₁)
    (h : F.map g ≫ θ₁.hom = θ₀.hom ≫ g') {i j : ℤ} (hij : (ComplexShape.up ℤ).Rel i j) :
    haveI := additive_mapMat F
    Nonempty ((F.mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.double ((Mat_.embedding C).map g) hij) ≅
      HomologicalComplex.double ((Mat_.embedding D).map g') hij) := by
  classical
  have := additive_mapMat F
  have hne : i ≠ j := by
    have : i + 1 = j := hij
    omega
  let K := HomologicalComplex.double ((Mat_.embedding C).map g) hij
  let L := HomologicalComplex.double ((Mat_.embedding D).map g') hij
  let α₀ : F.mapMat_.obj ((Mat_.embedding C).obj X₀) ≅ (Mat_.embedding D).obj Y₀ :=
    (Mat_.embedding D).mapIso θ₀
  let α₁ : F.mapMat_.obj ((Mat_.embedding C).obj X₁) ≅ (Mat_.embedding D).obj Y₁ :=
    (Mat_.embedding D).mapIso θ₁
  let c₀ : F.mapMat_.obj (K.X i) ≅ L.X i :=
    F.mapMat_.mapIso (HomologicalComplex.doubleXIso₀ _ hij) ≪≫ α₀ ≪≫
      (HomologicalComplex.doubleXIso₀ _ hij).symm
  let c₁ : F.mapMat_.obj (K.X j) ≅ L.X j :=
    F.mapMat_.mapIso (HomologicalComplex.doubleXIso₁ _ hij hne) ≪≫ α₁ ≪≫
      (HomologicalComplex.doubleXIso₁ _ hij hne).symm
  let c : ∀ p, F.mapMat_.obj (K.X p) ≅ L.X p := fun p =>
    if h₀ : p = i then h₀ ▸ c₀
    else if h₁ : p = j then h₁ ▸ c₁
    else (Functor.map_isZero F.mapMat_ (HomologicalComplex.isZero_double_X _ _ p h₀ h₁)).iso
      (HomologicalComplex.isZero_double_X _ _ p h₀ h₁)
  have hi : c i = c₀ := dif_pos rfl
  have hj : c j = c₁ := (dif_neg hne.symm).trans (dif_pos rfl)
  refine ⟨HomologicalComplex.Hom.isoOfComponents c fun p q hpq => ?_⟩
  change (c p).hom ≫ L.d p q = F.mapMat_.map (K.d p q) ≫ (c q).hom
  by_cases hp : p = i
  · subst hp
    obtain rfl : j = q := (ComplexShape.up ℤ).next_eq hij hpq
    have hα : α₀.hom ≫ (Mat_.embedding D).map g' =
        F.mapMat_.map ((Mat_.embedding C).map g) ≫ α₁.hom := by
      change (Mat_.embedding D).map θ₀.hom ≫ _ =
        (Mat_.embedding D).map (F.map g) ≫ (Mat_.embedding D).map θ₁.hom
      rw [← Functor.map_comp, ← Functor.map_comp, h]
    rw [hi, hj, HomologicalComplex.double_d _ hij hne, HomologicalComplex.double_d _ hij hne]
    simp only [c₀, c₁, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      Iso.inv_hom_id_assoc, Functor.map_comp]
    rw [← F.mapMat_.map_comp_assoc (HomologicalComplex.doubleXIso₁ _ hij hne).inv,
      Iso.inv_hom_id, F.mapMat_.map_id, Category.id_comp, reassoc_of% hα]
  · rw [HomologicalComplex.double_d_eq_zero₀ _ hij _ _ hp,
      HomologicalComplex.double_d_eq_zero₀ _ hij _ _ hp, Functor.map_zero, Limits.zero_comp,
      Limits.comp_zero]

end Double

variable (R : Type) [CommRing R]

/-! ### One crossing -/

open ArcDiagram in
/-- **The bracket of a turned crossing** is the bracket of the crossing with the strand on top
in the turned numbering. -/
theorem nonempty_turnedRadial_crossingBracket (ρ : Fin 4) (ov ov' : Bool)
    (ho : ov' = (ov != decide (ρ = 1 ∨ ρ = 3)))
    (h : (turnedRadial (Equiv.addRight ρ)).IsDrawable) :
    Nonempty (boundedAboveOperation ((turnedRadial (Equiv.addRight ρ)).shiftedDotOp h)
        (isSlotAdditive_shiftedDotOp R (turnedRadial (Equiv.addRight ρ)) h)
        (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
        (fun _ => crossingBracket R ov') (fun _ => boundedAbove_crossingBracket R ov') ≅
      crossingBracket R ov) := by
  let D := turnedRadial (Equiv.addRight ρ)
  let F := Functor.pi' (fun _ : Fin 1 => 𝟭 (ShiftedDotted R 4)) ⋙ D.shiftedDotOp h
  have hF := isSlotAdditive_shiftedDotOp R D h
  have : F.Additive := ⟨fun {X Y f g} => by
    let c : (X ⟶ Y) → ((fun _ : Fin 1 => X) ⟶ fun _ : Fin 1 => Y) := fun u _ => u
    have key : ∀ u : X ⟶ Y, c u = Function.update (c f) 0 u :=
      fun u => funext fun i => by rw [Subsingleton.elim i 0, Function.update_self]
    change (D.shiftedDotOp h).map (c (f + g)) = (D.shiftedDotOp h).map (c f) +
      (D.shiftedDotOp h).map (c g)
    rw [key (f + g), key g]
    exact (hF _ _ (c f) 0 f g).trans (congrArg (· + _)
      (congrArg (D.shiftedDotOp h).map (key f).symm))⟩
  obtain ⟨i₁⟩ := nonempty_boundedAboveOperation_unique (H := D.shiftedDotOp h) hF
    (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) (crossingBracket R ov')
    (boundedAbove_crossingBracket R ov')
  have hp : ∀ x, D.pair (TangleDiagram.relabel (Equiv.refl _) (fun _ => ρ) x) =
      TangleDiagram.relabel (Equiv.refl _) (fun _ => ρ) ((radial 4).pair x) := by
    rintro (q | ⟨i, p⟩)
    · rfl
    · exact congrArg Sum.inl ((Equiv.addRight ρ).symm_apply_apply p)
  let I := fun b => TangleDiagram.relabelIso (D := radial 4) (D' := D) (e := Equiv.refl (Fin 1))
    (r := fun _ => ρ) hp (Equiv.refl (Fin 0)) (O := fun _ => crossingSmoothing ov b)
    (O' := fun _ => crossingSmoothing ov' b) fun _ => TangleDiagram.crossingRot ov b ρ ov' b ho rfl
  let A := fun b => (I b).symm.trans (radialIso (crossingSmoothing ov b))
  let θ : ∀ (b : Bool) (s : ℤ), F.obj (ShiftedDotted.of R (crossingSmoothing ov' b) s) ≅
      ShiftedDotted.of R (crossingSmoothing ov b) s :=
    fun b s => ShiftedDotted.isoOfIso R (A b) (Fin.sum_univ_one fun _ => s)
  have hI : ∀ b, (I b).trans (A b) = radialIso (crossingSmoothing ov b) := fun b =>
    Smoothing.Iso.ext (Equiv.ext fun x => congrArg _ ((I b).loop.symm_apply_apply x))
  have hC : (D.map fun _ => crossingCob ov' false true).comp (Cobordism.ofIso (A true)) =
      (Cobordism.ofIso (A false)).comp (crossingCob ov false true) := by
    refine (Cobordism.ofIso_comp_eq_comp_ofIso (A false) (A true) _ _ ?_).symm
    rw [TangleDiagram.relabel_map_eq_transport (D := radial 4) (D' := D) hp (Equiv.refl (Fin 0))
      (O₁ := fun _ => crossingSmoothing ov false) (O₂ := fun _ => crossingSmoothing ov true)
      (fun _ => TangleDiagram.crossingRot ov false ρ ov' false ho rfl)
      (fun _ => TangleDiagram.crossingRot ov true ρ ov' true ho rfl)
      (C := fun _ => crossingCob ov false true)
      fun _ => TangleDiagram.crossingCob_isRot ov false true ρ ov' false true ho rfl rfl,
      Cobordism.transport_transport, hI, hI]
    exact radial_map_eq_transport _
  have hsq : F.map (bracketSaddle R ov') ≫ (θ true 1).hom =
      (θ false 0).hom ≫ bracketSaddle R ov := by
    refine (ShiftedDotted.forget R 4).map_injective ?_
    change D.dotlMap R h (fun _ => Cob3Dotl.homMk R
        (DottedCobordism.ofCobordism (crossingCob ov' false true))) ≫
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso (A true))) =
      Cob3Dotl.homMk R (DottedCobordism.ofCobordism (Cobordism.ofIso (A false))) ≫
        Cob3Dotl.homMk R (DottedCobordism.ofCobordism (crossingCob ov false true))
    refine (congrArg (· ≫ _) ((D.dotlMap_homMk R h fun _ => DottedCobordism.ofCobordism
      (crossingCob ov' false true)).trans
        (congrArg (Cob3Dotl.homMk R) (D.dotMap_ofCobordism _)))).trans ?_
    refine (Cob3Dotl.homMk_comp R _ _).trans (Eq.trans (congrArg (Cob3Dotl.homMk R) ?_)
      (Cob3Dotl.homMk_comp R _ _).symm)
    exact (DottedCobordism.ofCobordism_comp _ _).symm.trans
      ((congrArg DottedCobordism.ofCobordism hC).trans (DottedCobordism.ofCobordism_comp _ _))
  obtain ⟨i₂⟩ := nonempty_mapSummands_double F (bracketSaddle R ov') (bracketSaddle R ov)
    (θ false 0) (θ true 1) hsq (show (ComplexShape.up ℤ).Rel 0 1 by simp)
  exact ⟨i₁ ≪≫ i₂⟩

/-! ### Cabled crossings -/

variable (m : ℕ)

/-- The rotation by `ρ` quarters of a circle with `m` points on each quarter. -/
def turnPoints (ρ : Fin 4) : Fin (4 * m) ≃ Fin (4 * m) :=
  finProdFinEquiv.symm.trans
    (((Equiv.addRight ρ).prodCongr (Equiv.refl (Fin m))).trans finProdFinEquiv)

/-- A turn adds to the side and keeps the index. -/
theorem turnPoints_finProdFinEquiv (ρ s : Fin 4) (p : Fin m) :
    turnPoints m ρ (finProdFinEquiv (s, p)) = finProdFinEquiv (s + ρ, p) := by
  simp [turnPoints]

/-- Turning commutes with the rotation of the circle. -/
theorem turnPoints_finRotate (ρ : Fin 4) (q : Fin (4 * m)) :
    turnPoints m ρ (finRotate (4 * m) q) = finRotate (4 * m) (turnPoints m ρ q) := by
  obtain ⟨⟨s, p⟩, rfl⟩ := finProdFinEquiv.surjective q
  have hrot : finRotate 4 s + ρ = finRotate 4 (s + ρ) := by
    simp only [finRotate_apply]
    exact add_right_comm s 1 ρ
  by_cases hp : (p : ℕ) + 1 = m
  · rw [ArcDiagram.finRotate_finProdFinEquiv_last s p ⟨0, p.pos⟩ hp rfl,
      turnPoints_finProdFinEquiv, turnPoints_finProdFinEquiv,
      ArcDiagram.finRotate_finProdFinEquiv_last (s + ρ) p ⟨0, p.pos⟩ hp rfl, hrot]
  · have hlt : (p : ℕ) + 1 < m := by omega
    rw [ArcDiagram.finRotate_finProdFinEquiv_succ s p ⟨p + 1, hlt⟩ rfl,
      turnPoints_finProdFinEquiv, turnPoints_finProdFinEquiv,
      ArcDiagram.finRotate_finProdFinEquiv_succ (s + ρ) p ⟨p + 1, hlt⟩ rfl]

/-- A turn of the points is drawable. -/
theorem isDrawable_turnedRadial_turnPoints (ρ : Fin 4) :
    (ArcDiagram.turnedRadial (turnPoints m ρ)).IsDrawable :=
  ArcDiagram.isDrawable_turnedRadial _ (turnPoints_finRotate m ρ)

/-- The cells of the grid turned by one quarter counterclockwise. -/
def gridQuarter : Fin m ×ₗ Fin m ≃ Fin m ×ₗ Fin m where
  toFun c := toLex ((ofLex c).2.rev, (ofLex c).1)
  invFun c := toLex ((ofLex c).2, (ofLex c).1.rev)
  left_inv c := by simp
  right_inv c := by simp

/-- The cells of the grid turned by `ρ` quarters. -/
def gridTurn (ρ : ℕ) : Fin m ×ₗ Fin m ≃ Fin m ×ₗ Fin m :=
  (gridQuarter m) ^ ρ

/-- The marked points of the grid turned by one quarter. -/
def gridTurnEnd :
    ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m) → ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m) :=
  Sum.map (turnPoints m 1) (Sigma.map (gridQuarter m) fun _ => (· + 1))

/-- A quarter turn on the holes of the grid. -/
theorem gridTurnEnd_gridHole (a b : Fin m) (d : Fin 4) :
    gridTurnEnd m (gridHole a b d) = gridHole b.rev a (d + 1) := rfl

/-- A quarter turn on the sides of the grid. -/
theorem gridTurnEnd_gridSide (s : Fin 4) (p : Fin m) :
    gridTurnEnd m (gridSide s p) = gridSide (s + 1) p :=
  congrArg Sum.inl (turnPoints_finProdFinEquiv m 1 s p)

/-- **The grid is symmetric under quarter turns.** -/
theorem gridPair_gridTurnEnd (x : ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m)) :
    gridPair (gridTurnEnd m x) = gridTurnEnd m (gridPair x) := by
  induction x using grid_cases with
  | side s p =>
    fin_cases s <;> simp [gridTurnEnd_gridSide, gridPair_gridSide, gridPairSide,
      gridTurnEnd_gridHole] <;> simp [gridHole, Fin.ext_iff, Fin.val_rev]
    all_goals omega
  | hole a b d =>
    have := a.isLt
    have := b.isLt
    fin_cases d <;> simp only [gridTurnEnd_gridHole, gridPair_gridHole, gridPairHole] <;>
      dsimp <;> split_ifs
    all_goals simp only [gridTurnEnd_gridHole, gridTurnEnd_gridSide]
    all_goals simp [gridHole, gridSide, Fin.ext_iff, Fin.val_rev]
    all_goals omega

open Fin.NatCast in
/-- Turning the grid by quarters `n` times. -/
theorem gridTurnEnd_iterate (n : ℕ) (x : ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m)) :
    (gridTurnEnd m)^[n] x =
      Sum.map (turnPoints m (n : Fin 4)) (Sigma.map (gridTurn m n) fun _ => (· + (n : Fin 4)))
        x := by
  induction n with
  | zero =>
    rcases x with q | ⟨c, d⟩
    · obtain ⟨⟨s, p⟩, rfl⟩ := finProdFinEquiv.surjective q
      exact congrArg Sum.inl (by simp [turnPoints_finProdFinEquiv])
    · exact congrArg Sum.inr (by simp [Sigma.map, gridTurn])
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    rcases x with q | ⟨c, d⟩
    · obtain ⟨⟨s, p⟩, rfl⟩ := finProdFinEquiv.surjective q
      exact congrArg Sum.inl (by simp [turnPoints_finProdFinEquiv, add_assoc])
    · exact congrArg Sum.inr (by simp [Sigma.map, gridTurn, pow_succ', add_assoc])

/-- The turned grid: the outer circle of the grid renumbered. -/
def turnedGrid (ρ : Fin 4) : ArcDiagram (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m) where
  pair x := Sum.map (turnPoints m ρ).symm id (gridPair (Sum.map (turnPoints m ρ) id x))
  pair_pair x := by simp [Sum.map_map, gridPair_gridPair]
  pair_ne x h := gridPair_ne (Sum.map (turnPoints m ρ) id x) (by
    have h' := congrArg (Sum.map (turnPoints m ρ) id) h
    simpa [Sum.map_map] using h')
  loops := 0

/-- The turned grid is drawable. -/
theorem isDrawable_turnedGrid (ρ : Fin 4) : (turnedGrid m ρ).IsDrawable := by
  refine (ArcDiagram.isDrawable_congr (D := turnedGrid m ρ) (D' := gridArcs m)
    (Equiv.sumCongr (turnPoints m ρ) (Equiv.refl _)) ?_ ?_).2 (isDrawable_gridArcs m)
  · rintro (q | ⟨c, d⟩)
    · refine congrArg Sum.inl ?_
      rw [Equiv.eq_symm_apply, ← turnPoints_finRotate, Equiv.apply_symm_apply]
    · rfl
  · intro x
    change Sum.map (turnPoints m ρ) id (Sum.map (turnPoints m ρ).symm id _) = _
    simp [Sum.map_map, gridArcs]

open ArcDiagram in
/-- **A turned cabled crossing** is the cabled crossing with the strand on top in the turned
numbering. -/
theorem nonempty_turnedRadial_cabledCrossing (ρ : Fin 4) (ov ov' : Bool)
    (ho : ov' = (ov != decide (ρ = 1 ∨ ρ = 3))) :
    Nonempty (boundedAboveOperation
        ((turnedRadial (turnPoints m ρ)).shiftedDotOp (isDrawable_turnedRadial_turnPoints m ρ))
        (isSlotAdditive_shiftedDotOp R (turnedRadial (turnPoints m ρ))
          (isDrawable_turnedRadial_turnPoints m ρ))
        (Or.inl rfl : StepsByOne (ComplexShape.up ℤ))
        (fun _ => cabledCrossing R m ov') (fun _ => boundedAbove_cabledCrossing R m ov') ≅
      cabledCrossing R m ov) := by
  have hsmall : (turnedRadial (Equiv.addRight ρ)).IsDrawable :=
    isDrawable_turnedRadial _ fun q => by
      simp only [Equiv.coe_addRight, finRotate_apply]
      exact add_right_comm q 1 ρ
  have hT := isDrawable_turnedGrid m ρ
  have hid : ∀ x : ArcEnd (Fin m ×ₗ Fin m) (fun _ => 4) (4 * m),
      Sum.map (turnPoints m ρ) id (Sum.map (turnPoints m ρ).symm id x) = x := fun x => by
    simp [Sum.map_map]
  -- the turned grid is the grid with turned cells
  have hturn : ∀ x, (turnedGrid m ρ).pair
      (Sum.map id (Sigma.map (gridTurn m ρ) fun _ => Equiv.addRight ρ) x) =
      Sum.map id (Sigma.map (gridTurn m ρ) fun _ => Equiv.addRight ρ) ((gridArcs m).pair x) := by
    intro x
    have key : ∀ y, Sum.map id (Sigma.map (gridTurn m ρ) fun _ => Equiv.addRight ρ) y =
        Sum.map (turnPoints m ρ).symm id ((gridTurnEnd m)^[(ρ : ℕ)] y) := fun y => by
      rw [gridTurnEnd_iterate, Fin.cast_val_eq_self]
      rcases y with q | z <;> simp
    change Sum.map (turnPoints m ρ).symm id (gridPair (Sum.map (turnPoints m ρ) id _)) = _
    rw [key, key, hid]
    exact congrArg (Sum.map (turnPoints m ρ).symm id)
      ((Function.Commute.iterate_right (f := gridPair)
        (fun y => gridPair_gridTurnEnd m y) (ρ : ℕ)) x)
  obtain ⟨i₁⟩ := nonempty_boundedAboveOperation_turnOuter (R := R) (turnPoints m ρ)
    (isDrawable_turnedRadial_turnPoints m ρ) (gridArcs m) (isDrawable_gridArcs m)
    (turnedGrid m ρ) hT (fun x => congrArg (Sum.map (turnPoints m ρ).symm id)
      (congrArg gridPair (hid x))) rfl
    (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) (fun _ => crossingBracket R ov')
    fun _ => boundedAbove_crossingBracket R ov'
  obtain ⟨i₂⟩ := nonempty_boundedAboveOperation_turnHoles (R := R) (k := 4 * m)
    (ks := fun _ => 4) (ks' := fun _ => 4) (gridTurn m ρ)
    (fun _ => Equiv.addRight ρ) (fun _ => hsmall) (gridArcs m) (isDrawable_gridArcs m)
    (turnedGrid m ρ) hT hturn rfl
    (Or.inl rfl : StepsByOne (ComplexShape.up ℤ)) (fun _ => crossingBracket R ov')
    fun _ => boundedAbove_crossingBracket R ov'
  exact ⟨i₁.symm ≪≫ i₂ ≪≫ boundedAboveMapIso _ _ _ (Or.inl rfl) fun _ =>
    (nonempty_turnedRadial_crossingBracket R ρ ov ov' ho hsmall).some⟩

end BarNatan
