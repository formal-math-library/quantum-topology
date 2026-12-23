/-
The second and the third Reidemeister move for single crossings in stacks of complexes.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.CableMoves
import Canon.Lemmas.BarNatan.JonesWenzl.CrossingFamilies
import Canon.Lemmas.BarNatan.SaddleRigid
import Canon.Lemmas.TemperleyLieb.GeneratorDiagram

/-!
# The moves of single crossings

The square of two crossings of opposite kinds on the same strands collapses to the identity
tangle.  For the third move let `a`, `b` be adjacent crossings of one kind.  Conjugated by `a b`
the generator in the extension `a` becomes the neighbouring generator, by the pair moves of a cap
and of a cup, so the conjugate is the cone of a multiple of the neighbouring saddle; the
multiple is a unit, since under a cap the cone is a single smoothing.  Hence it is `b`.

## Main results

* `BarNatan.signedLetter_cancel`, `BarNatan.signedLetter_braid`: the two moves.
* `BarNatan.letterMoves`: the moves from which those of cables follow.
-/

open CategoryTheory Limits

noncomputable section

namespace BarNatan

open TemperleyLiebB (Diagram)
open ShiftedDotted (IsSaddleHom isSaddleHom_crossingEdge)
open TwistedSum

attribute [local instance] additive_mapMat

variable {R : Type} [CommRing R] {N i j : ℕ}

/-- The shape of the complexes of signed crossings. -/
private abbrev up : ComplexShape ℤ := ComplexShape.up ℤ

/-- It steps by one. -/
private theorem upSteps : StepsByOne up := Or.inl rfl

/-- Stacking on top is linear. -/
theorem stackTop_map_smul {a b c : ℕ} (X : ShiftedDotted R (b + c))
    {Y Y' : ShiftedDotted R (a + b)} (r : R) (g : Y ⟶ Y') :
    (stackTop a X).map (r • g) = r • (stackTop a X).map g := by
  have key : ∀ u : Y ⟶ Y', (fun l => (stackSlotsHom (𝟙 X) u l).hom) =
      Function.update (fun l => (stackSlotsHom (𝟙 X) g l).hom) (1 : Fin 2) u.hom := fun u => by
    funext l
    match l with
    | ⟨0, _⟩ => exact (Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide) u.hom
      (fun l => (stackSlotsHom (𝟙 X) g l).hom)).symm
    | ⟨1, _⟩ => exact (Function.update_self (1 : Fin 2) u.hom
      (fun l => (stackSlotsHom (𝟙 X) g l).hom)).symm
  refine WideSubcategory.hom_ext _ ?_
  change (stackArcs a b c).dotlMap R (isDrawable_stackArcs a b c)
      (fun l => (stackSlotsHom (𝟙 X) (r • g) l).hom) =
    r • (stackArcs a b c).dotlMap R (isDrawable_stackArcs a b c)
      (fun l => (stackSlotsHom (𝟙 X) g l).hom)
  rw [key (r • g), key g]
  exact (stackArcs a b c).dotlMap_update_smul R (isDrawable_stackArcs a b c) _ _ _ _

/-- The generator absorbs a copy of itself and closes one circle. -/
theorem cupCap_comp_cupCap (h : i + 1 < N) :
    (Diagram.cupCap i h).comp (Diagram.cupCap i h) = Diagram.cupCap i h ∧
      (Diagram.cupCap i h).loops (Diagram.cupCap i h) = 1 :=
  ⟨Diagram.cupCap_comp_of_bottom_arc i h _ (TemperleyLiebB.cupCapPartner_inl_left i h),
    Diagram.cupCap_loops_of_bottom_arc i h _ (TemperleyLiebB.cupCapPartner_inl_left i h)⟩

/-- A cup above a cap is the generator. -/
theorem capDiagram_comp_cupDiagram (h : i + 1 < N) :
    (capDiagram N i h).comp (cupDiagram N i h) = Diagram.cupCap i h ∧
      (capDiagram N i h).loops (cupDiagram N i h) = 0 := by
  match N, h with
  | n + 2, h => exact Diagram.capAt_comp_cupAt i (by omega)
  | 0, h => exact absurd h (by omega)
  | 1, h => exact absurd h (by omega)

/-! ### The second move -/

/-- **The two kinds of a crossing cancel.** -/
theorem signedLetter_cancel (a : Fin (N - 1)) (o : Bool) :
    StackClass.mk (signedLetter R (a, o)) * StackClass.mk (signedLetter R (a, !o)) = 1 := by
  have h : (a : ℕ) + 1 < N := by omega
  rw [← StackClass.mk_stack, ← StackClass.mk_id, StackClass.mk_eq_mk]
  have hT : (up).Rel (-1) 0 := by simp
  have hF : (up).Rel 0 1 := by simp
  have d := fun o b s => crossingObj_diagram (R := R) h o b s
  have ee := cupCap_comp_cupCap h
  cases o
  · change Nonempty (HomotopyEquiv
      (stackComplex upSteps (twoTermOf (crossingEdge R a h false 0) hF)
        (twoTermOf (crossingEdge R a h true (-1)) hT) (boundedAbove_twoTermOf _ hF)
        (boundedAbove_twoTermOf _ hT)) _)
    have h00 := stackObj_of_diagrams (d false false 0) (d true false (-1))
      (P := Diagram.cupCap a h) ⟨Diagram.comp_id _, Diagram.loops_id_right _⟩
    have h10 := stackObj_of_diagrams (d false true (0 + 1)) (d true false (-1)) ee
    have h11 := stackObj_of_diagrams (d false true (0 + 1)) (d true true (-1 + 1))
      (P := Diagram.cupCap a h) ⟨Diagram.id_comp _, Diagram.loops_id_left _⟩
    have h01 := stackObj_of_diagrams (d false false 0) (d true true (-1 + 1))
      (P := Diagram.id N) ⟨Diagram.id_comp _, Diagram.loops_id_left _⟩
    obtain ⟨_, W, φ, hW, hφ⟩ := exists_twoSummands_of_saddles _ _
      ((isSaddleHom_crossingEdge a h false 0).stackLeft _ (d true false (-1)).2 (Or.inl h00.2))
      ((isSaddleHom_crossingEdge a h true (-1)).stackRight _ (d false true (0 + 1)).2
        (Or.inr h11.2)) _ h00 h10 h11
      (by simp [shift_stackObj, shift_crossingObj])
      (by simp [shift_stackObj, shift_crossingObj])
    obtain ⟨E⟩ := nonempty_homotopyEquiv_square_upper upSteps (crossingEdge R a h false 0)
      (crossingEdge R a h true (-1)) hF hT (boundedAbove_twoTermOf _ hF)
      (boundedAbove_twoTermOf _ hT) W hW φ hφ
    exact nonempty_homotopyEquiv_single_of_diagram (Iso.refl _) E h01
      ⟨Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _⟩
      (by simp [shift_stackObj, shift_crossingObj, ShiftedDotted.shift_of])
  · change Nonempty (HomotopyEquiv
      (stackComplex upSteps (twoTermOf (crossingEdge R a h true (-1)) hT)
        (twoTermOf (crossingEdge R a h false 0) hF) (boundedAbove_twoTermOf _ hT)
        (boundedAbove_twoTermOf _ hF)) _)
    have h00 := stackObj_of_diagrams (d true false (-1)) (d false false 0)
      (P := Diagram.cupCap a h) ⟨Diagram.id_comp _, Diagram.loops_id_left _⟩
    have h01 := stackObj_of_diagrams (d true false (-1)) (d false true (0 + 1)) ee
    have h11 := stackObj_of_diagrams (d true true (-1 + 1)) (d false true (0 + 1))
      (P := Diagram.cupCap a h) ⟨Diagram.comp_id _, Diagram.loops_id_right _⟩
    have h10 := stackObj_of_diagrams (d true true (-1 + 1)) (d false false 0)
      (P := Diagram.id N) ⟨Diagram.id_comp _, Diagram.loops_id_left _⟩
    obtain ⟨_, W, φ, hW, hφ⟩ := exists_twoSummands_of_saddles _ _
      ((isSaddleHom_crossingEdge a h false 0).stackRight _ (d true false (-1)).2 (Or.inl h00.2))
      ((isSaddleHom_crossingEdge a h true (-1)).stackLeft _ (d false true (0 + 1)).2
        (Or.inr h11.2)) _ h00 h01 h11
      (by simp [shift_stackObj, shift_crossingObj])
      (by simp [shift_stackObj, shift_crossingObj])
    obtain ⟨E⟩ := nonempty_homotopyEquiv_square_lower upSteps (crossingEdge R a h true (-1))
      (crossingEdge R a h false 0) hT hF (boundedAbove_twoTermOf _ hT)
      (boundedAbove_twoTermOf _ hF) W hW φ hφ
    exact nonempty_homotopyEquiv_single_of_diagram (Iso.refl _) E h10
      ⟨Smoothing.toDiagram_ofDiagram _, Smoothing.loopCount_ofDiagram _⟩
      (by simp [shift_stackObj, shift_crossingObj, ShiftedDotted.shift_of])

/-! ### A cap or a cup through crossings -/

/-- The pair move under a shifted cap. -/
theorem nonempty_cap_pairMove (hi : i + 1 < N) (hj : j + 1 < N) (hij : j + 1 = i ∨ i + 1 = j)
    (o : Bool) (s : ℤ) {p q : ℤ} (hpq : (up).Rel p q) (r t : ℤ) {d v : ℤ} (hd : r + (p + q) = d)
    (hv : t + (2 * s + 1) = v) :
    Nonempty (HomotopyEquiv
      (stackComplex upSteps (oneSummand up r (capObj R i hi t))
        (stackComplex upSteps (signedCrossing R j hj o s hpq) (signedCrossing R i hi o s hpq)
          (boundedAbove_twoTermOf _ hpq) (boundedAbove_twoTermOf _ hpq))
        (boundedAbove_oneSummand r _) (boundedAbove_stackComplex _ _ _))
      (oneSummand up d (capObj R j hj v))) := by
  subst hd hv
  exact nonempty_homotopyEquiv_shift upSteps _
    (nonempty_pairMove_oneSummand upSteps o s hpq hi hj hij _ _ rfl rfl) r t

/-- The pair move above a cup with one summand. -/
theorem nonempty_cup_pairMove (hi : i + 1 < N) (hj : j + 1 < N) (hij : j + 1 = i ∨ i + 1 = j)
    (o : Bool) (s : ℤ) {p q : ℤ} (hpq : (up).Rel p q) {d v : ℤ} (hd : p + q = d)
    (hv : 2 * s + 1 = v) :
    Nonempty (HomotopyEquiv
      (stackComplex upSteps
        (stackComplex upSteps (signedCrossing R i hi o s hpq) (signedCrossing R j hj o s hpq)
          (boundedAbove_twoTermOf _ hpq) (boundedAbove_twoTermOf _ hpq))
        (oneSummand up 0 (cupObj R i hi 0)) (boundedAbove_stackComplex _ _ _)
        (boundedAbove_oneSummand 0 _))
      (oneSummand up d (cupObj R j hj v))) := by
  subst hd hv
  have hA : boundedAbove (signedCrossing R i hi o s hpq) := boundedAbove_twoTermOf _ hpq
  have hB : boundedAbove (signedCrossing R j hj o s hpq) := boundedAbove_twoTermOf _ hpq
  obtain ⟨α⟩ := nonempty_stackComplex_assoc (hc := upSteps) hA hB
    (boundedAbove_oneSummand 0 (cupObj R i hi 0))
  obtain ⟨e⟩ := nonempty_stackComplex_oneSummand_bot (c := N) upSteps (cupObj R i hi 0)
    (signedCrossing R j hj o s hpq) hB (boundedAbove_oneSummand 0 _)
  have hM : boundedAbove (((stackBot N (cupObj R i hi 0)).mapMat_.mapHomologicalComplex up).obj
      (signedCrossing R j hj o s hpq)) :=
    let ⟨b, hb⟩ := hB
    ⟨b, fun r hr => (stackBot N (cupObj R i hi 0)).mapMat_.map_isZero (hb r hr)⟩
  obtain ⟨E⟩ := nonempty_homotopyEquiv_pairMove_cup (R := R) upSteps o s hpq hi hj hij hA hM
  exact ⟨((HomotopyEquiv.ofIso (α ≪≫ stackComplexMapIso upSteps hA
    (boundedAbove_stackComplex _ hB (boundedAbove_oneSummand 0 _)) hA hM (Iso.refl _) e)).trans
      E).trans (HomotopyEquiv.ofIso (singleIsoOneSummand _ _))⟩

/-! ### Cones of multiples of one morphism -/

section Cone

variable {k k' : ℕ} {A B : ShiftedDotted R k}

/-- The coefficient of a twist of one summand by another. -/
theorem exists_coeff (t : Twist (oneSummand up 0 B) (oneSummand up (-1) A)) {D : A ⟶ B}
    (hD : ∀ f : A ⟶ B, ∃ r : R, f = r • D) :
    ∃ r : R, ∀ x : ((oneSummand up (-1) A).X (-1)).ι, ∀ y : ((oneSummand up 0 B).X 0).ι,
      t.θ (-1) 0 x y = r • D := by
  obtain ⟨r, hr⟩ := hD (t.θ (-1) 0 ⟨rfl⟩ ⟨rfl⟩)
  exact ⟨r, fun x y => hr⟩

/-- A twisted sum of two summands in the degrees `-1`, `0` is bounded above. -/
theorem boundedAbove_twistedSum_oneSummand
    (t : Twist (oneSummand up 0 B) (oneSummand up (-1) A)) : boundedAbove (twistedSum t) := by
  refine ⟨0, fun r hr => ?_⟩
  have : IsEmpty ((twistedSum t).X r).ι := ⟨fun x => match x with
    | Sum.inl x => absurd x.down (by omega)
    | Sum.inr x => absurd x.down (by omega)⟩
  exact isZero_mat_of_isEmpty _

/-- The coefficient of a cone that a linear functor carries to one smoothing is a unit. -/
theorem isUnit_coeff (G : ShiftedDotted R k ⥤ ShiftedDotted R k') [G.Additive]
    (hG : ∀ {X Y : ShiftedDotted R k} (r : R) (f : X ⟶ Y), G.map (r • f) = r • G.map f)
    (t : Twist (oneSummand up 0 B) (oneSummand up (-1) A)) {r : R} {D : A ⟶ B}
    (h : ∀ x y, t.θ (-1) 0 x y = r • D) {Z : ShiftedDotted R k'}
    (e : HomotopyEquiv ((G.mapMat_.mapHomologicalComplex up).obj (twistedSum t))
      (oneSummand up (-1) Z)) : IsUnit r := by
  classical
  set L := (G.mapMat_.mapHomologicalComplex up).obj (twistedSum t)
  have h₁ : (up).Rel 0 1 := by simp
  have h₀ : (up).Rel (-1) 0 := by simp
  have hd : L.d 0 1 = 0 := by
    have : IsEmpty (L.X 1).ι := ⟨fun x => match x with
      | Sum.inl x => absurd x.down (by decide)
      | Sum.inr x => absurd x.down (by decide)⟩
    exact (isZero_mat_of_isEmpty (L.X 1)).eq_of_tgt _ _
  have hcomm := e.homotopyHomInvId.comm 0
  rw [dNext_eq _ h₁, prevD_eq _ h₀, hd, zero_comp, zero_add, HomologicalComplex.comp_f,
    (isZero_oneSummand (c := up) Z (show (0 : ℤ) ≠ -1 by decide)).eq_of_tgt (e.hom.f 0) 0,
    zero_comp, HomologicalComplex.id_f] at hcomm
  set η := e.homotopyHomInvId.hom 0 (-1)
  let x₀ : (L.X 0).ι := Sum.inl ⟨rfl⟩
  let z₀ : (L.X (-1)).ι := Sum.inr ⟨rfl⟩
  have : Subsingleton (L.X (-1)).ι := ⟨fun z w => match z, w with
    | Sum.inl z, _ => absurd z.down (by decide)
    | _, Sum.inl w => absurd w.down (by decide)
    | Sum.inr ⟨_⟩, Sum.inr ⟨_⟩ => rfl⟩
  have hent := congrFun (congrFun hcomm x₀) x₀
  change (0 : (L.X 0).X x₀ ⟶ (L.X 0).X x₀) =
    (∑ z, (η x₀ z ≫ G.map ((twistedSum t).d (-1) 0 z x₀) : (L.X 0).X x₀ ⟶ (L.X 0).X x₀)) +
      ((𝟙 (L.X 0) : Mat_.Hom _ _) x₀ x₀ : (L.X 0).X x₀ ⟶ (L.X 0).X x₀) at hent
  rw [Fintype.sum_subsingleton _ z₀, Mat_.id_apply_self,
    show (twistedSum t).d (-1) 0 z₀ x₀ = t.θ (-1) 0 ⟨rfl⟩ ⟨rfl⟩ from rfl,
    show t.θ (-1) 0 ⟨rfl⟩ ⟨rfl⟩ = r • D from h ⟨rfl⟩ ⟨rfl⟩] at hent
  have key : ∀ f : G.obj B ⟶ G.obj A, 0 = f ≫ G.map (r • D) + 𝟙 (G.obj B) → IsUnit r := by
    intro f hf
    rw [hG, Linear.comp_smul] at hf
    exact ShiftedDotted.isUnit_of_smul_eq_id (r := r) (-(f ≫ G.map D))
      ((smul_neg _ _).trans (neg_eq_iff_add_eq_zero.2 hf.symm))
  exact key (η x₀ z₀) hent

/-- A summand multiplied by a unit. -/
def unitSummandIso (B : ShiftedDotted R k) (u : Rˣ) : B ≅ B where
  hom := (u : R) • 𝟙 B
  inv := ((u⁻¹ : Rˣ) : R) • 𝟙 B
  hom_inv_id := by
    rw [Linear.smul_comp, Category.id_comp, smul_smul, Units.mul_inv, one_smul]
  inv_hom_id := by
    rw [Linear.smul_comp, Category.id_comp, smul_smul, Units.inv_mul, one_smul]

/-- **Cones of unit multiples of one morphism are isomorphic.** -/
theorem nonempty_twistedSum_iso (t t' : Twist (oneSummand up 0 B) (oneSummand up (-1) A))
    {r r' : R} (hr : IsUnit r) (hr' : IsUnit r') {D : A ⟶ B} (h : ∀ x y, t.θ (-1) 0 x y = r • D)
    (h' : ∀ x y, t'.θ (-1) 0 x y = r' • D) : Nonempty (twistedSum t ≅ twistedSum t') := by
  obtain ⟨u, rfl⟩ := hr
  obtain ⟨u', rfl⟩ := hr'
  let a := oneSummandMapIso (c := up) 0 (unitSummandIso B (u⁻¹ * u'))
  have hθ : ∀ i l, t.θ i l ≫ a.hom.f l = t'.θ i l := by
    intro i l
    ext x y
    obtain rfl : i = -1 := x.down
    obtain rfl : l = 0 := y.down
    change ∑ z : PLift ((0 : ℤ) = 0), t.θ (-1) 0 x z ≫ (unitSummandIso B (u⁻¹ * u')).hom = _
    have hy : ∀ z : PLift ((0 : ℤ) = 0), z = y := fun z => Subsingleton.elim (α := PLift _) z y
    refine (Finset.sum_eq_single_of_mem _ (Finset.mem_univ (α := PLift ((0 : ℤ) = 0)) y)
      fun z _ hz => absurd (hy z) hz).trans ?_
    rw [h, h', unitSummandIso]
    have key : ((u : R) • D) ≫ (((u⁻¹ * u' : Rˣ) : R) • 𝟙 B) = (u' : R) • D := by
      rw [Linear.comp_smul, Category.comp_id, smul_smul, ← Units.val_mul, mul_comm,
        mul_inv_cancel_left]
    exact key
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun l =>
    { hom := triHom (a.hom.f l) 0 (𝟙 _)
      inv := triHom (a.inv.f l) 0 (𝟙 _)
      hom_inv_id := (triHom_comp _ _ _ _ _ _).trans ((triHom_congr
        (by rw [← HomologicalComplex.comp_f, a.hom_inv_id, HomologicalComplex.id_f]) (by simp)
        (Category.comp_id _)).trans triHom_id)
      inv_hom_id := (triHom_comp _ _ _ _ _ _).trans ((triHom_congr
        (by rw [← HomologicalComplex.comp_f, a.inv_hom_id, HomologicalComplex.id_f]) (by simp)
        (Category.comp_id _)).trans triHom_id) }) fun i l _ => ?_⟩
  change triHom (a.hom.f i) 0 (𝟙 _) ≫ triHom _ _ _ = triHom _ _ _ ≫ triHom (a.hom.f l) 0 (𝟙 _)
  refine (triHom_comp _ _ _ _ _ _).trans (Eq.trans ?_ (triHom_comp _ _ _ _ _ _).symm)
  refine triHom_congr (a.hom.comm i l) ?_ (by simp)
  simp [hθ]

end Cone

/-! ### The third move -/

/-- The conjugate of a generator by two crossings is the neighbouring generator. -/
theorem nonempty_conjugate_generator (hi : i + 1 < N) (hj : j + 1 < N)
    (hij : i + 1 = j ∨ j + 1 = i) :
    let a := signedLetter (N := N) R (⟨i, by omega⟩, true)
    let b := signedLetter (N := N) R (⟨j, by omega⟩, true)
    let a' := signedLetter (N := N) R (⟨i, by omega⟩, false)
    let b' := signedLetter (N := N) R (⟨j, by omega⟩, false)
    Nonempty (HomotopyEquiv
      (stackComplex upSteps
        (stackComplex upSteps (a.stack b).1 (oneSummand up (-1)
          (crossingObj R i hi true false (-1)))
          (a.stack b).2 (boundedAbove_oneSummand _ _))
        (b'.stack a').1 (boundedAbove_stackComplex _ _ _) (b'.stack a').2)
      (oneSummand up (-1) (crossingObj R j hj true false (-1)))) := by
  intro a b a' b'
  have hT : (up).Rel (-1) 0 := by simp
  have hF : (up).Rel 0 1 := by simp
  have hX := (a.stack b).2
  have hX' := (b'.stack a').2
  set M := oneSummand up (-1)
    (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id (N - 2))) (-1))
  have hM : boundedAbove M := boundedAbove_oneSummand _ _
  set C := oneSummand up 0 (capObj R i hi 0)
  set U := oneSummand up 0 (cupObj R i hi 0)
  have hC : boundedAbove C := boundedAbove_oneSummand _ _
  have hU : boundedAbove U := boundedAbove_oneSummand _ _
  have hMC := boundedAbove_stackComplex upSteps hM hC
  have gen : ∀ (l : ℕ) (hl : l + 1 < N) (u v w : ℤ), u + (v + w) = -1 →
      Nonempty (stackObj (cupObj R l hl u) (stackObj
        (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id (N - 2))) v) (capObj R l hl w)) ≅
          crossingObj R l hl true false (-1)) := by
    intro l hl u v w huvw
    refine ⟨ShiftedDotted.isoOfDiagram _ _ ?_ ?_ ?_⟩
    · rw [toDiagram_stackObj, toDiagram_stackObj, (cupObj_diagram hl u).1,
        (capObj_diagram hl w).1, ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram,
        Diagram.comp_id, (capDiagram_comp_cupDiagram hl).1, toDiagram_crossingObj]
      rfl
    · rw [loopCount_stackObj, loopCount_stackObj, toDiagram_stackObj, (cupObj_diagram hl u).1,
        (cupObj_diagram hl u).2, (capObj_diagram hl w).1, (capObj_diagram hl w).2,
        ShiftedDotted.smoothing_of, Smoothing.toDiagram_ofDiagram, Smoothing.loopCount_ofDiagram,
        Diagram.comp_id, Diagram.loops_id_right, (capDiagram_comp_cupDiagram hl).2,
        loopCount_crossingObj]
    · simp [shift_stackObj, shift_crossingObj, cupObj, capObj, ShiftedDotted.shift_of, huvw]
  -- the generator as cup, shift, cap
  obtain ⟨g⟩ := gen i hi 0 (-1) 0 (by norm_num)
  obtain ⟨f₁⟩ := nonempty_stack_oneSummand upSteps (-1) 0
    (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id (N - 2))) (-1)) (capObj R i hi 0)
  obtain ⟨f₂⟩ := nonempty_stack_oneSummand upSteps 0 (-1 + 0) (cupObj R i hi 0) (stackObj
    (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id (N - 2))) (-1)) (capObj R i hi 0))
  let eE : stackComplex upSteps U (stackComplex upSteps M C hM hC) hU hMC ≅
      oneSummand up (-1) (crossingObj R i hi true false (-1)) :=
    stackComplexMapIso upSteps hU hMC (boundedAbove_oneSummand _ _) (boundedAbove_oneSummand _ _)
      (Iso.refl _) f₁ ≪≫ f₂ ≪≫ eqToIso (by norm_num) ≪≫ oneSummandMapIso (-1) g
  -- the two factors beside it
  obtain ⟨P⟩ := nonempty_cup_pairMove (R := R) hi hj (hij.symm) true (-1) hT
    (d := -1) (v := -1) rfl rfl
  obtain ⟨P'⟩ := nonempty_cap_pairMove (R := R) hi hj (hij.symm) false 0 hF 0 0
    (d := 1) (v := 1) rfl rfl
  set U' := oneSummand up (-1) (cupObj R j hj (-1))
  have hU' : boundedAbove U' := boundedAbove_oneSummand _ _
  obtain ⟨α₁⟩ := nonempty_stackComplex_assoc (hc := upSteps) hX hU hMC
  obtain ⟨E₁⟩ := nonempty_homotopyEquiv_stackComplex upSteps
    (boundedAbove_stackComplex upSteps hX hU) hMC hU' hMC ⟨P⟩ ⟨HomotopyEquiv.refl _⟩
  have E₂ := (HomotopyEquiv.ofIso (stackComplexMapIso upSteps hX (boundedAbove_oneSummand _ _) hX
    (boundedAbove_stackComplex upSteps hU hMC) (Iso.refl _) eE.symm ≪≫ α₁.symm)).trans E₁
  obtain ⟨E₃⟩ := nonempty_homotopyEquiv_stackComplex upSteps
    (boundedAbove_stackComplex upSteps hX (boundedAbove_oneSummand _ _)) hX'
    (boundedAbove_stackComplex upSteps hU' hMC) hX' ⟨E₂⟩ ⟨HomotopyEquiv.refl _⟩
  obtain ⟨α₂⟩ := nonempty_stackComplex_assoc (hc := upSteps) hU' hMC hX'
  obtain ⟨α₃⟩ := nonempty_stackComplex_assoc (hc := upSteps) hM hC hX'
  obtain ⟨E₄⟩ := nonempty_homotopyEquiv_stackComplex upSteps hM
    (boundedAbove_stackComplex upSteps hC hX') hM (boundedAbove_oneSummand _ _)
    ⟨HomotopyEquiv.refl _⟩ ⟨P'⟩
  obtain ⟨E₅⟩ := nonempty_homotopyEquiv_stackComplex upSteps hU'
    (boundedAbove_stackComplex upSteps hMC hX') hU'
    (boundedAbove_stackComplex upSteps hM (boundedAbove_oneSummand _ _))
    ⟨HomotopyEquiv.refl _⟩ ⟨(HomotopyEquiv.ofIso α₃).trans E₄⟩
  obtain ⟨g'⟩ := gen j hj (-1) (-1) 1 (by norm_num)
  obtain ⟨f₃⟩ := nonempty_stack_oneSummand upSteps (-1) 1
    (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id (N - 2))) (-1)) (capObj R j hj 1)
  obtain ⟨f₄⟩ := nonempty_stack_oneSummand upSteps (-1) (-1 + 1) (cupObj R j hj (-1)) (stackObj
    (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id (N - 2))) (-1)) (capObj R j hj 1))
  exact ⟨((E₃.trans (HomotopyEquiv.ofIso α₂)).trans E₅).trans (HomotopyEquiv.ofIso
    (stackComplexMapIso upSteps hU'
      (boundedAbove_stackComplex upSteps hM (boundedAbove_oneSummand _ _))
      (boundedAbove_oneSummand _ _) (boundedAbove_oneSummand _ _) (Iso.refl _) f₃ ≪≫ f₄ ≪≫
        eqToIso (by norm_num) ≪≫ oneSummandMapIso (-1) g'))⟩

/-- A cap on the conjugate crossing is a cap. -/
theorem nonempty_cap_conjugate (hi : i + 1 < N) (hj : j + 1 < N) (hij : i + 1 = j ∨ j + 1 = i) :
    let a := signedLetter (N := N) R (⟨i, by omega⟩, true)
    let b := signedLetter (N := N) R (⟨j, by omega⟩, true)
    let a' := signedLetter (N := N) R (⟨i, by omega⟩, false)
    let b' := signedLetter (N := N) R (⟨j, by omega⟩, false)
    Nonempty (HomotopyEquiv
      (stackComplex upSteps (oneSummand up 0 (capObj R j hj 0))
        (((a.stack b).stack a).stack (b'.stack a')).1 (boundedAbove_oneSummand _ _)
        (((a.stack b).stack a).stack (b'.stack a')).2)
      (oneSummand up (-1) (capObj R j hj (-2)))) := by
  intro a b a' b'
  have hT : (up).Rel (-1) 0 := by simp
  have hF : (up).Rel 0 1 := by simp
  set C := oneSummand up 0 (capObj R j hj 0)
  have hC : boundedAbove C := boundedAbove_oneSummand _ _
  have hX := (a.stack b).2
  have hXA := ((a.stack b).stack a).2
  have hX' := (b'.stack a').2
  obtain ⟨α₁⟩ := nonempty_stackComplex_assoc (hc := upSteps) hC hXA hX'
  obtain ⟨α₂⟩ := nonempty_stackComplex_assoc (hc := upSteps) hC hX a.2
  obtain ⟨P⟩ := nonempty_cap_pairMove (R := R) hj hi hij true (-1) hT 0 0
    (d := -1) (v := -1) rfl rfl
  obtain ⟨K⟩ := nonempty_homotopyEquiv_shift upSteps (a.2)
    (nonempty_kink_oneSummand upSteps true (-1) hT hi a.2 (d := -1) (v := -2) rfl rfl) (-1) (-1)
  obtain ⟨E₁⟩ := nonempty_homotopyEquiv_stackComplex upSteps
    (boundedAbove_stackComplex upSteps hC hX) a.2 (boundedAbove_oneSummand _ _) a.2
    ⟨P⟩ ⟨HomotopyEquiv.refl _⟩
  obtain ⟨E₂⟩ := nonempty_homotopyEquiv_stackComplex upSteps
    (boundedAbove_stackComplex upSteps hC hXA) hX' (boundedAbove_oneSummand _ _) hX'
    ⟨((HomotopyEquiv.ofIso α₂.symm).trans E₁).trans K⟩ ⟨HomotopyEquiv.refl _⟩
  obtain ⟨P'⟩ := nonempty_cap_pairMove (R := R) hi hj hij.symm false 0 hF (-1 + -1) (-1 + -2)
    (d := -1) (v := -2) rfl rfl
  exact ⟨((HomotopyEquiv.ofIso α₁.symm).trans E₂).trans P'⟩

/-- **A crossing conjugated by itself and a neighbour is the neighbour.** -/
theorem signedLetter_conjugate (hi : i + 1 < N) (hj : j + 1 < N)
    (hij : i + 1 = j ∨ j + 1 = i) :
    let a := signedLetter (N := N) R (⟨i, by omega⟩, true)
    let b := signedLetter (N := N) R (⟨j, by omega⟩, true)
    let a' := signedLetter (N := N) R (⟨i, by omega⟩, false)
    let b' := signedLetter (N := N) R (⟨j, by omega⟩, false)
    StackClass.mk a * StackClass.mk b * StackClass.mk a * (StackClass.mk b' * StackClass.mk a') =
      StackClass.mk b := by
  intro a b a' b'
  simp only [← StackClass.mk_stack]
  rw [StackClass.mk_eq_mk]
  have hT : (up).Rel (-1) 0 := by simp
  set X := a.stack b
  set X' := b'.stack a'
  set A := crossingObj R j hj true false (-1)
  set B := crossingObj R j hj true true (-1 + 1)
  -- `a` as an extension
  obtain ⟨s⟩ := nonempty_doubleSplitting (crossingEdge R i hi true (-1)) hT (by norm_num)
  have b₀ := boundedAbove_oneSummand (c := up) 0 (crossingObj R i hi true true (-1 + 1))
  have b₁ := boundedAbove_oneSummand (c := up) (-1) (crossingObj R i hi true false (-1))
  let s₁ := stackSplittingBot upSteps s b₀ b₁ a.2 X.2
  let s₂ := stackSplittingTop upSteps s₁ (boundedAbove_stackComplex upSteps X.2 b₀)
    (boundedAbove_stackComplex upSteps X.2 b₁) (X.stack a).2 X'.2
  -- its conjugate ends
  have hone : ∀ (l : ℕ) (hl : l + 1 < N), Nonempty
      (oneSummand up 0 (crossingObj R l hl true true (-1 + 1)) ≅
        (BddTangleComplex.id (R := R) (N := N)).1) := fun l hl =>
    ⟨oneSummandMapIso 0 (ShiftedDotted.isoOfDiagram _
      (ShiftedDotted.of R (Smoothing.ofDiagram (Diagram.id N)) 0)
      ((toDiagram_crossingObj l hl true true _).trans (Smoothing.toDiagram_ofDiagram _).symm)
      ((loopCount_crossingObj l hl true true _).trans (Smoothing.loopCount_ofDiagram _).symm)
      (by simp [shift_crossingObj, ShiftedDotted.shift_of])) ≪≫ (diagramIsoOneSummand _).symm⟩
  obtain ⟨e₀⟩ := hone i hi
  obtain ⟨e₀'⟩ := hone j hj
  have hA : StackClass.mk ((X.stack ⟨_, b₀⟩).stack X') = 1 := by
    have h1 : StackClass.mk (⟨_, b₀⟩ : BddTangleComplex R N) = 1 :=
      StackClass.mk_eq_mk.2 ⟨HomotopyEquiv.ofIso e₀⟩
    rw [StackClass.mk_stack, StackClass.mk_stack, h1, mul_one]
    simp only [X, X', StackClass.mk_stack]
    have hbb : StackClass.mk b * StackClass.mk b' = 1 := signedLetter_cancel _ true
    have haa : StackClass.mk a * StackClass.mk a' = 1 := signedLetter_cancel _ true
    rw [mul_assoc, ← mul_assoc (StackClass.mk b), hbb, one_mul, haa]
  obtain ⟨eA⟩ := StackClass.mk_eq_mk.1 (hA.trans StackClass.mk_id.symm)
  obtain ⟨eB⟩ := nonempty_conjugate_generator (R := R) hi hj hij
  obtain ⟨t, ⟨E⟩⟩ := s₂.exists_replace (eA.trans (HomotopyEquiv.ofIso e₀'.symm)) eB
  -- `b` as an extension
  obtain ⟨sb⟩ := nonempty_doubleSplitting (crossingEdge R j hj true (-1)) hT (by norm_num)
  -- one coefficient for each, both units
  have hpair : A.smoothing.pair ≠ B.smoothing.pair := fun hp =>
    TemperleyLiebB.Diagram.cupCap_ne_id j hj <| by
      have h1 := toDiagram_crossingObj (R := R) j hj true false (-1)
      have h2 := toDiagram_crossingObj (R := R) j hj true true (-1 + 1)
      have h3 : A.smoothing.toDiagram = B.smoothing.toDiagram := Subtype.ext (funext fun x => by
        change (boundaryEquiv N N).symm (A.smoothing.pair _) =
          (boundaryEquiv N N).symm (B.smoothing.pair _)
        rw [hp])
      exact h1.symm.trans (h3.trans h2)
  obtain ⟨D, hD⟩ := ShiftedDotted.exists_forall_eq_smul A B
    (Fintype.card_eq_zero_iff.1 (loopCount_crossingObj j hj true false _))
    (Fintype.card_eq_zero_iff.1 (loopCount_crossingObj j hj true true _))
    (Or.inr ⟨by simp [A, B, shift_crossingObj], hpair⟩)
  obtain ⟨r, hr⟩ := exists_coeff t hD
  obtain ⟨r', hr'⟩ := exists_coeff sb.twist hD
  have key : ∀ (u : Twist (oneSummand up 0 B) (oneSummand up (-1) A)) (x : R),
      (∀ y z, u.θ (-1) 0 y z = x • D) →
      ∀ (K : BddTangleComplex R N), HomotopyEquiv K.1 (twistedSum u) →
      Nonempty (HomotopyEquiv
        (stackComplex upSteps (oneSummand up 0 (capObj R j hj 0)) K.1
          (boundedAbove_oneSummand _ _) K.2) (oneSummand up (-1) (capObj R j hj (-2)))) →
      IsUnit x := by
    rintro u x hu K eK ⟨e'⟩
    obtain ⟨e₁⟩ := nonempty_stackComplex_oneSummand_top (a := N) upSteps (capObj R j hj 0)
      (twistedSum u) (boundedAbove_oneSummand 0 _) (boundedAbove_twistedSum_oneSummand u)
    obtain ⟨e₂⟩ := nonempty_homotopyEquiv_stackComplex upSteps
      (boundedAbove_oneSummand 0 (capObj R j hj 0)) (boundedAbove_twistedSum_oneSummand u)
      (boundedAbove_oneSummand 0 _) K.2 ⟨HomotopyEquiv.refl _⟩ ⟨eK.symm⟩
    exact isUnit_coeff (stackTop N (capObj R j hj 0)) (fun r f => stackTop_map_smul _ r f) u hu
      (((HomotopyEquiv.ofIso e₁.symm).trans e₂).trans e')
  have hu := key t r hr ((X.stack a).stack X') E (nonempty_cap_conjugate (R := R) hi hj hij)
  have hu' := key sb.twist r' hr' b (HomotopyEquiv.ofIso sb.iso)
    (nonempty_kink_oneSummand upSteps true (-1) hT hj b.2 rfl rfl)
  obtain ⟨F⟩ := nonempty_twistedSum_iso t sb.twist hu hu' hr hr'
  exact ⟨(E.trans (HomotopyEquiv.ofIso F)).trans (HomotopyEquiv.ofIso sb.iso.symm)⟩

/-- **Adjacent crossings of one kind satisfy the braid relation.** -/
theorem signedLetter_braid (x y : Fin (N - 1)) (h : (x : ℕ) + 1 = y) :
    StackClass.mk (signedLetter R (x, true)) * StackClass.mk (signedLetter R (y, true)) *
        StackClass.mk (signedLetter R (x, true)) =
      StackClass.mk (signedLetter R (y, true)) * StackClass.mk (signedLetter R (x, true)) *
        StackClass.mk (signedLetter R (y, true)) := by
  have h1 := signedLetter_conjugate (R := R) (show (x : ℕ) + 1 < N by omega)
    (show (y : ℕ) + 1 < N by omega) (Or.inl h)
  have ha := signedLetter_cancel (R := R) x false
  have hb := signedLetter_cancel (R := R) y false
  simp only at h1
  set a := StackClass.mk (signedLetter R (x, true))
  set b := StackClass.mk (signedLetter R (y, true))
  set a' := StackClass.mk (signedLetter R (x, false))
  set b' := StackClass.mk (signedLetter R (y, false))
  calc a * b * a = a * b * a * (b' * (a' * a) * b) := by
        rw [show a' * a = 1 from ha, mul_one, show b' * b = 1 from hb, mul_one]
    _ = a * b * a * (b' * a') * a * b := by simp only [mul_assoc]
    _ = b * a * b := by rw [h1]

/-- **The moves of single crossings.** -/
theorem letterMoves (R : Type) [CommRing R] (N : ℕ) : LetterMoves R N :=
  ⟨signedLetter_cancel, signedLetter_braid⟩

end BarNatan

end
