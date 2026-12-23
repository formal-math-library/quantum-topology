import Canon.CobordismProgram.Retract.Proofs.Formal.Sides
import Canon.CobordismProgram.Retract.Proofs.Minus.Translate
import Canon.Lemmas.CobordismProgram.SequentialUnion

/-!
# The negative side of the wall

Forgetting the wall is a weak equivalence at every index from the bordisms with a wall on the
negative side to all framed bordisms: the translations exhaust these by the negative side, and
translating the negative side away from the wall is homotopic to the identity.

## Main definitions

* `CobordismProgram.Retract.minusForget n`: the map to the framed bordisms.

## Main results

* `CobordismProgram.Retract.isWeakEquivalence_minusForget_app`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits Bundle HigherCat HigherBord
  CobordismLow CobordismLow.Local

noncomputable section

namespace CobordismProgram.Retract

variable {n : ℕ}

/-- The framed bordisms, as a diagram. -/
abbrev frDiagram (n : ℕ) : Diagram (n + 1) := Functor.uncurry.obj (PBordFrGamma (n + 1) (n + 1))

/-- The bordisms with a wall on the negative side among the framed bordisms. -/
def minusForget (n : ℕ) : (minusSub n).toDiagram ⟶ frDiagram n :=
  (minusSub n).ι ≫ Functor.uncurry.map (PBordFrWallGamma.forget n (n + 1))

variable {d : Index (n + 1)} {L : SimplexCategoryᵒᵖ}

/-- A framed tuple on the negative side, as one with a wall. -/
def ofNegative (p : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1) d.1
      (fun i => (d.2.unop i).len) L.unop.len)
    (h : ∀ β, ∀ z ∈ p.1.2 β, z.1.1.1 0 < 0) : ((minusSub n).toDiagram.obj d).obj L :=
  ⟨⟨p, fun β => ⟨GraphInf.isTransverse_of_disjoint_wall _
    (Set.disjoint_left.2 fun z hz h0 => (h β z hz).ne h0),
      fun z hz h0 => absurd h0 (h β z hz).ne⟩⟩, h⟩

/-- The negative side moved away from the wall at the time of weights. -/
def minusStep (w : Fin (L.unop.len + 1) → ℝ) (p : ((minusSub n).toDiagram.obj d).obj L) :
    ((minusSub n).toDiagram.obj d).obj L :=
  ofNegative (translateTuple w 1 p.1.1) fun β z hz => by
    have h := p.2 β (translateTriple w 1 z) hz
    simp only [translateTriple, Function.update_self, one_mul] at h
    have ht : 0 ≤ ExtSimplex.stepTime w z.1.1.2.2 := Real.smoothTransition.nonneg _
    linarith

/-- The motion away from the wall, as a pairing with the interval. -/
def minusPairing (d : Index (n + 1)) :
    (minusSub n).toDiagram.obj d ⊗ (Δ[1] : SSet.{0}) ⟶ (minusSub n).toDiagram.obj d where
  app L := TypeCat.ofHom fun p => minusStep (interWeight p.2) p.1
  naturality L L' f := by
    ext p : 3
    exact Subtype.ext (Subtype.ext
      (translateTuple_spatial p.1.1.1 f.unop.toOrderHom (interWeight p.2) 1).symm)

/-- The negative side translated by one away from the wall. -/
def minusAway (d : Index (n + 1)) :
    (minusSub n).toDiagram.obj d ⟶ (minusSub n).toDiagram.obj d where
  app L := TypeCat.ofHom (minusStep fun _ => 1)
  naturality L L' f := by
    ext p : 3
    exact Subtype.ext (Subtype.ext
      (translateTuple_spatial p.1.1 f.unop.toOrderHom (fun _ => 1) 1).symm)

/-- It is homotopic to the identity, so a weak equivalence. -/
theorem isWeakEquivalence_minusAway (d : Index (n + 1)) :
    HigherCat.IsWeakEquivalence (minusAway d) := by
  refine (isWeakEquivalence_id _).of_homotopyClass_eq (HomotopyClass.mk_eq_of_homotopy
    { h := minusPairing d
      h₀ := ?_
      h₁ := ?_
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx })
  · ext L p
    refine Subtype.ext (Subtype.ext ?_)
    have hw : interWeight (SSet.ι₀.app L p).2 = fun _ => 0 := funext fun _ => Nat.cast_zero
    exact (congrArg (translateTuple · 1 p.1.1) hw).trans (translateTuple_zero p.1.1 1)
  · ext L p
    refine Subtype.ext (Subtype.ext ?_)
    have hw : interWeight (SSet.ι₁.app L p).2 = fun _ => 1 := funext fun _ => Nat.cast_one
    exact congrArg (translateTuple · 1 p.1.1) hw

/-- The negative side moved up to the side below the height `N`. -/
def minusUp (d : Index (n + 1)) (N : ℕ) :
    (minusSub n).toDiagram.obj d ⟶ (frDiagram n).obj d where
  app L := TypeCat.ofHom fun p => translateTuple (fun _ => 1) (-(N : ℝ)) p.1.1
  naturality L L' f := by
    ext p : 3
    exact (translateTuple_spatial p.1.1 f.unop.toOrderHom (fun _ => 1) _).symm

/-- Moving one step away and one more up is moving up. -/
theorem minusAway_minusUp (d : Index (n + 1)) (N : ℕ) :
    minusAway d ≫ minusUp d (N + 1) = minusUp d N := by
  ext L p
  refine (translateTuple_translateTuple p.1.1 _ 1).trans ?_
  exact congrArg (fun b => translateTuple (fun _ => 1) b p.1.1) (by push_cast; ring)

/-- The iterated motions away from the wall. -/
def minusIter (d : Index (n + 1)) : ℕ → ((minusSub n).toDiagram.obj d ⟶
    (minusSub n).toDiagram.obj d)
  | 0 => 𝟙 _
  | N + 1 => minusIter d N ≫ minusAway d

/-- The sequence of the negative side and its translations. -/
def minusSequence (d : Index (n + 1)) : ℕ ⥤ SSet.{0} :=
  Functor.ofSequence fun _ => minusAway d

/-- The framed bordisms as its union. -/
def upCocone (d : Index (n + 1)) : Cocone (minusSequence d) where
  pt := (frDiagram n).obj d
  ι := NatTrans.ofSequence (minusUp d) fun N => by
    simp only [minusSequence, Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
    exact (minusAway_minusUp d N).trans (Category.comp_id _).symm

/-- The framed bordisms are the union. -/
def isColimitUpCocone (d : Index (n + 1)) : IsColimit (upCocone d) := by
  refine isColimitOfUnion _ (fun N L p p' h => ?_) fun L x => ?_
  · refine Subtype.ext (Subtype.ext ?_)
    have h' : translateTuple (fun _ => 1) (-(N : ℝ)) p.1.1 =
        translateTuple (fun _ => 1) (-(N : ℝ)) p'.1.1 := h
    have h'' := congrArg (translateTuple (fun _ => 1) (N : ℝ)) h'
    simpa [translateTuple_translateTuple, translateTuple_by_zero] using h''
  · obtain ⟨N, hN⟩ := exists_fst_lt x
    refine ⟨N, ofNegative (translateTuple (fun _ => 1) N x) fun β z hz => ?_, ?_⟩
    · have h := hN β (translateTriple (fun _ => 1) (N : ℝ) z) hz
      simp only [translateTriple, Function.update_self, ExtSimplex.stepTime_one, mul_one] at h
      linarith
    · exact (translateTuple_translateTuple (n := n) x (-(N : ℝ)) N).trans
        ((congrArg (fun b => translateTuple (n := n) (fun _ => 1) b x) (neg_add_cancel _)).trans
          (translateTuple_by_zero x _))

/-- **Forgetting the wall on the negative side is a weak equivalence** at every index. -/
theorem isWeakEquivalence_minusForget_app (d : Index (n + 1)) :
    HigherCat.IsWeakEquivalence ((minusForget n).app d) := by
  have hiter : ∀ N, HigherCat.IsWeakEquivalence (minusIter d N) := fun N => by
    induction N with
    | zero => exact isWeakEquivalence_id _
    | succ N ih => exact ih.comp (isWeakEquivalence_minusAway d)
  let F : ℕ ⥤ SSet.{0} := Functor.ofSequence fun _ => 𝟙 ((minusSub n).toDiagram.obj d)
  let f : F ⟶ minusSequence d := NatTrans.ofSequence (minusIter d) fun N => by
    simp only [F, minusSequence, minusIter, Functor.ofSequence_map_homOfLE_succ]
    exact Category.id_comp _
  have hF : ∀ N : ℕ, F.map (homOfLE N.le_succ) ≫ 𝟙 ((minusSub n).toDiagram.obj d) =
      𝟙 _ ≫ ((Functor.const ℕ).obj ((minusSub n).toDiagram.obj d)).map (homOfLE N.le_succ) :=
    fun N => by
      simp only [F, Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_map]
      rfl
  let c : Cocone F := ⟨_, NatTrans.ofSequence (fun _ => 𝟙 _) hF⟩
  refine isWeakEquivalence_of_isColimit f hiter (c := c)
    (isColimitOfUnion c (fun _ _ _ _ h => h) fun _ x => ⟨0, x, rfl⟩) (isColimitUpCocone d)
    ((minusForget n).app d) fun N => ?_
  have hN : ∀ N, minusIter d N ≫ minusUp d N = (minusForget n).app d := fun N => by
    induction N with
    | zero =>
      ext L p
      show translateTuple (fun _ => 1) (-((0 : ℕ) : ℝ)) p.1.1 = p.1.1
      rw [Nat.cast_zero, neg_zero, translateTuple_by_zero]
    | succ N ih => rw [minusIter, Category.assoc, minusAway_minusUp, ih]
  exact (Category.id_comp _).trans (hN N).symm

end CobordismProgram.Retract
