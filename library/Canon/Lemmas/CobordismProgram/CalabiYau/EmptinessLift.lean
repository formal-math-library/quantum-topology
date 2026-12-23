import Canon.Lemmas.CobordismProgram.CalabiYau.EmptinessTheory
import Canon.Lemmas.CobordismProgram.CalabiYau.EvalValues
import Canon.Lemmas.CobordismProgram.CalabiYau.HemisphereCut
import Canon.Lemmas.CobordismProgram.CalabiYau.LiftsInTarget
import Canon.Lemmas.CobordismProgram.MonotoneSquareAdjoint

/-!
# The lift of the theory that records where the bordisms are empty

Its value on a point is `Z`, on the arcs of a cut circle the arrows between the unit and `Z`,
and on a disc the 2-morphism from the idempotent of the unit to the identity: a counit.

## Main definitions

* `CobordismProgram.emptinessLift E`: the lift.

## Main results

* `CobordismProgram.isCounitLift_emptinessLift`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherBord Bundle
open HigherCat.NUpleSimplicialSpace (truncation)
open scoped Classical

noncomputable section

namespace CobordismProgram

variable {X : Type} [TopologicalSpace X] (E : X → Type) [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]

/-- The theory that records where the bordisms are empty, as a vertex of the space of theories. -/
def emptinessTheory : (symmMonoidalFun (ncPart E) (monotoneSquareGamma true)).core _⦋0⦌ :=
  symmMonoidalFun.ofNatTrans (emptinessTrans (EuclideanSpace ℝ (Fin 2)) E)

/-- Its lift over the round discs. -/
def emptinessLift : (circleLifts E (monotoneSquareGamma true)
    (isSymmetricMonoidalComplete_monotoneSquareGamma true)) _⦋0⦌ :=
  (evalDiscs E (monotoneSquareGamma true)
    (isSymmetricMonoidalComplete_monotoneSquareGamma true)).app _ (emptinessTheory E)

variable (k : (roundDiscs E : SSet.{0}) _⦋0⦌)
  (T : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌)

/-- The value on a cut records where the cut circle is empty. -/
theorem cutValue_emptinessLift :
    cutValue E (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true)
      (emptinessLift E) T =
      (((monotoneSquareGamma true).obj (1 : ℕ)).map (relabelLow ⦋2⦌).op).app _
        ((((emptinessTrans (EuclideanSpace ℝ (Fin 2)) E).app (1 : ℕ)).app
          ((appendZeroFunctor 1 1).op.obj (op fun _ => ⦋2⦌))).app _ T) :=
  congrArg ((((monotoneSquareGamma true).obj (1 : ℕ)).map (relabelLow ⦋2⦌).op).app _)
    ((congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (emptinessTheory E))
      (evalDiscs_theory_evalAt E (monotoneSquareGamma true)
        (isSymmetricMonoidalComplete_monotoneSquareGamma true) (op fun _ => ⦋2⦌) T)).trans
      (coherentNat.evalAt_ofNatTrans _ _ _))

/-- The top face of a disc is the disc. -/
theorem roundDiscFaces_cTop : ((roundDiscFaces E).app cTop).app (op ⦋0⦌) k = k.1 := by
  have h : topHom (cTop) = 𝟙 cellTop := Prod.ext rfl (squareIndex.map_id _)
  show ((Functor.uncurry.obj (ncPart E)).map (topHom cTop)).app (op ⦋0⦌) k.1 = k.1
  rw [h, CategoryTheory.Functor.map_id]
  rfl

/-- The value on a disc records where the disc is empty. -/
theorem discCell_emptinessLift :
    upTarget.discCell E (isSymmetricMonoidalComplete_monotoneSquareGamma true)
        (emptinessLift E) k =
      (((monotoneSquareGamma true).obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _
        ((((emptinessTrans (EuclideanSpace ℝ (Fin 2)) E).app (1 : ℕ)).app cellTop.2).app
          _ k.1) := by
  refine congrArg ((((monotoneSquareGamma true).obj (1 : ℕ)).map (relabelHigh ⦋1⦌).op).app _) ?_
  refine (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌))) (emptinessTheory E))
      (evalDiscs_family_evalAt E (monotoneSquareGamma true)
        (isSymmetricMonoidalComplete_monotoneSquareGamma true)
        cTop k)).trans ?_
  refine (coherentNat.evalAt_ofNatTrans _ _ _).trans ?_
  exact congrArg (fun p => ((((emptinessTrans (EuclideanSpace ℝ (Fin 2)) E).app (1 : ℕ)).app
    cellTop.2).app (op ⦋0⦌)) p) (roundDiscFaces_cTop E k)

open upTarget (diagram)

/-- Nothing of a disc lies over either end interval of the direction of 1-morphisms, and nothing
over the upper end of the direction of 2-morphisms. -/
theorem not_occurs_disc (S : Set (Fin 1)) (a b u v : Fin 2)
    (h : a = b ∨ (u = 1 ∧ v = 1)) : ¬ Occurs k.1.1 S a b u v := by
  rintro ⟨β, -, z, hz, h0, h1⟩
  obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨v', c, x, fr, -, hc, -, hiff⟩ := k.2.2 z.1.1.2.2
  obtain ⟨w, t, hw, he⟩ := (hiff z rfl).1 hz
  have e := congrArg (fun z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) 0 => z.1.1.2.1) he
  rw [e] at h0 h1
  simp only [roundPoint, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  have g0 := And.intro ((k.2.1 0 a _).1.symm.trans_lt h0.1) (h0.2.trans_eq (k.2.1 0 b _).2)
  have g1 := And.intro ((k.2.1 1 u _).1.symm.trans_lt h1.1) (h1.2.trans_eq (k.2.1 1 v _).2)
  have hlt : (c 0 * w 0 + c 1 * w 1) ^ 2 < 4 := by
    nlinarith [sq_nonneg (c 0 * w 1 - c 1 * w 0), sq_nonneg (c 0), sq_nonneg (c 1)]
  rcases h with rfl | ⟨rfl, rfl⟩
  · revert g0
    fin_cases a <;> simp <;> intros <;> nlinarith
  · simp at g1
    nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]

/-- The values on a cut are those of the empty cells of the cut circle. -/
theorem diagram_cutValue_val {a b : Fin 3} (hab : a ≤ b) :
    (diagram (cutValue E (monotoneSquareGamma true)
      (isSymmetricMonoidalComplete_monotoneSquareGamma true) (emptinessLift E) T)).val a b 0 0 =
      decide (¬ Occurs T.1 (placesBetween (0 : Fin 2) 1) a b 0 0) := by
  rw [cutValue_emptinessLift]
  exact emptySquare_val ⟨T.1, T.2⟩ _ hab le_rfl

/-- The values on the upper face of a disc are those of its empty cells there. -/
theorem diagram_discCell_tgt {a b : Fin 2} (hab : a ≤ b) :
    (diagram (edgeTarget (pairLevels (monotoneSquareHo.target true) _⦋1⦌)
      (upTarget.discCell E (isSymmetricMonoidalComplete_monotoneSquareGamma true)
        (emptinessLift E) k))).val a b 0 0 =
      decide (¬ Occurs k.1.1 (placesBetween (0 : Fin 2) 1) a b 1 1) := by
  rw [discCell_emptinessLift]
  exact emptySquare_val k.1 _ hab le_rfl

variable {k T}

/-- The ends of a cut of a boundary circle are empty. -/
theorem not_occurs_cut_end
    (h : (((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ T =
      ((discFace E 0).app ⟨(1, none), Or.inl rfl⟩).app _ k) (S : Set (Fin 1)) (a : Fin 2) :
    ¬ Occurs T.1 S ((SimplexCategory.δ 1).toOrderHom a) ((SimplexCategory.δ 1).toOrderHom a)
      0 0 := by
  intro ho
  have ho' : Occurs ((((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ T).1 S a a 0 0 :=
    (occurs_reindex T.1 (fun i => (((appendZeroFunctor 1 1).map (fun _ => SimplexCategory.δ 1 :
      (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌)) i).toOrderHom) S a a 0 0).2 ho
  rw [h, discFace_app E 0] at ho'
  obtain ⟨β, -, z, hz, h0, h1⟩ := ho'
  obtain ⟨hz, -⟩ := hz
  obtain ⟨β', hz⟩ := Set.mem_iUnion.1 hz
  obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
  exact not_occurs_disc E k Set.univ a a 0 0 (Or.inl rfl) ⟨β', trivial, z, hz, h0, h1⟩

/-- The lift of the emptiness theory is a counit. -/
theorem isCounitLift_emptinessLift :
    IsCounitLift E (monotoneSquareGamma true) (isSymmetricMonoidalComplete_monotoneSquareGamma true)
      (emptinessLift E) := by
  refine upTarget.isCounitLift_of_values E _ _ fun k T hcut => ⟨fun a b => ?_, fun a b => ?_⟩
  · let d := diagram (cutValue E (monotoneSquareGamma true)
      (isSymmetricMonoidalComplete_monotoneSquareGamma true) (emptinessLift E) T)
    have hS : ∀ β : Fin 1, β ∈ placesBetween (0 : Fin 2) 1 := fun β => by
      obtain rfl : β = 0 := Subsingleton.elim _ _
      exact ⟨by decide, le_rfl⟩
    have h₀ : d.val 0 0 0 0 = true := (diagram_cutValue_val E T le_rfl).trans
      (decide_eq_true (not_occurs_cut_end E hcut.1 _ 0))
    have h₂ : d.val 2 2 0 0 = true := (diagram_cutValue_val E T le_rfl).trans
      (decide_eq_true (not_occurs_cut_end E hcut.1 _ 1))
    have h₁ : d.val 1 1 0 0 = false := by
      refine (diagram_cutValue_val E T le_rfl).trans (decide_eq_false (not_not.2 ?_))
      obtain ⟨y, ⟨u, ⟨hz, hbox⟩, rfl⟩, -⟩ := hcut.exists_equator
      exact ⟨0, hS 0, u, hz, hbox 0, hbox 1⟩
    have k₀ := d.and₁ 0 1 1 0 0 (by decide) le_rfl
    have k₁ := d.and₁ 1 1 2 0 0 le_rfl (by decide)
    have k₂ := d.and₁ 0 1 2 0 0 (by decide) (by decide)
    rw [h₁, Bool.and_false] at k₀
    rw [h₁, Bool.false_and] at k₁
    rw [← k₀, Bool.false_and] at k₂
    revert a b
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    exact ⟨⟨h₀, k₀.symm, k₂.symm⟩, ⟨(d.symm₁ 1 0 0 0).trans k₀.symm, h₁, k₁.symm⟩,
      (d.symm₁ 2 0 0 0).trans k₂.symm, (d.symm₁ 2 1 0 0).trans k₁.symm, h₂⟩
  · let e := diagram (edgeTarget (pairLevels (monotoneSquareHo.target true) _⦋1⦌)
      (upTarget.discCell E (isSymmetricMonoidalComplete_monotoneSquareGamma true)
        (emptinessLift E) k))
    have he : ∀ a b, a ≤ b → e.val a b 0 0 = true := fun a b hab =>
      (diagram_discCell_tgt E k hab).trans
        (decide_eq_true (not_occurs_disc E k _ a b 1 1 (Or.inr ⟨rfl, rfl⟩)))
    rcases le_total a b with hab | hab
    · exact he a b hab
    · exact (e.symm₁ a b 0 0).trans (he b a hab)

end CobordismProgram
