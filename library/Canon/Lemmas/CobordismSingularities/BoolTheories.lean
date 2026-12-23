import Canon.CobordismSingularities.LoopMorphisms
import Canon.Lemmas.Bordism.Higher.TrivialFixedPoint
import Canon.Lemmas.CobordismSingularities.PairsFacts
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.GammaMonoidFunctor

/-!
# Framed theories with values in two points

Every structure map of `HigherBord.boolTarget` is the identity of the discrete space on two
points, so a coherent map into it takes one value on all cells that a zigzag of structure maps
joins.  Every framed bordism is joined to a tuple of no bordisms, and any two of these are joined
through a pair of intervals, so a theory is given by its value at any one bordism.  An arrow out
of the unit is given by the value of its target.

## Main results

* `CobordismSingularities.constTheory_or`: a theory with values in two points is constant.
* `CobordismSingularities.boolTarget_arrow_ext`: an arrow is determined by its target.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherBord

noncomputable section

namespace CobordismSingularities

variable {n : ℕ}

/-- Every structure map of the diagram on two points is the identity. -/
theorem uncurry_boolTarget_map {d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (g : d ⟶ d') :
    (Functor.uncurry.obj (boolTarget n)).map g = 𝟙 _ := by
  show 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  exact Category.comp_id _

/-- Into two points a coherent map has the same value at a vertex and at its image under a
structure map. -/
theorem boolTarget_evalAt_map {F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    (φ : coherentNat F (Functor.uncurry.obj (boolTarget n)) _⦋0⦌)
    {d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (g : d ⟶ d') (x : F.obj d _⦋0⦌) :
    (coherentNat.evalAt d' ((F.map g).app _ x)).app _ φ = (coherentNat.evalAt d x).app _ φ := by
  rw [coherentNat.evalAt_map g (hasConstantPaths_discrete _) x, uncurry_boolTarget_map]
  rfl

/-- Two coherent maps into two points with the same values at all vertices are equal. -/
theorem boolTarget_ext {F : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
    {φ ψ : coherentNat F (Functor.uncurry.obj (boolTarget n)) _⦋0⦌}
    (h : ∀ (d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) (x : F.obj d _⦋0⦌),
      (coherentNat.evalAt d x).app _ φ = (coherentNat.evalAt d x).app _ ψ) : φ = ψ :=
  Subtype.ext (CoherentFamily.ext_of_evalAt_of_eq_discrete (V := fun _ => Bool) (fun _ => rfl)
    φ.2 ψ.2 fun d x => SSet.yonedaEquiv.injective (h d x))

/-- The vertex `e` of the multi-index `(1, …, 1)`. -/
def endVertex (n : ℕ) (e : Fin 2) : zeroIndex n ⟶ fun _ => ⦋1⦌ := fun _ =>
  SimplexCategory.const _ ⦋1⦌ e

/-- The interval `I` followed by the interval `(a, b)`. -/
def intervalThen (I : IntSimplex 0 0) (a b : ℝ) (hab : a < b) (ha : ∀ s, I.a 0 s ≤ a)
    (hb : ∀ s, I.b 0 s ≤ b) : IntSimplex 1 0 where
  a j _ := if (j : ℕ) = 0 then I.a 0 (ExtSimplex.vertex 0) else a
  b j _ := if (j : ℕ) = 0 then I.b 0 (ExtSimplex.vertex 0) else b
  smooth_a _ := ExtSimplex.isSmooth_const _
  smooth_b _ := ExtSimplex.isSmooth_const _
  lt j _ := by
    split
    · exact I.lt 0 _
    · exact hab
  a_mono i j h _ := by
    have h' : (i : ℕ) ≤ j := h
    split <;> split <;> first | omega | exact le_rfl | exact ha _
  b_mono i j h _ := by
    have h' : (i : ℕ) ≤ j := h
    split <;> split <;> first | omega | exact le_rfl | exact hb _

/-- The extended `0`-simplex is one point. -/
theorem extSimplex_zero_eq (s : ExtSimplex 0) : ExtSimplex.vertex 0 = s := by
  refine Subtype.ext (funext fun i => ?_)
  obtain rfl : i = 0 := Fin.fin_one_eq_zero i
  exact (Pi.single_eq_same (M := fun _ : Fin 1 => ℝ) 0 1).trans
    (((Fin.sum_univ_one s.1).symm.trans s.2).symm)

/-- Two empty tuples of framed bordisms of multi-index `(0, …, 0)` are the starts of empty tuples
of multi-index `(1, …, 1)` with a common end. -/
theorem exists_common_end
    (q q' : (((PBordFrGamma n n).obj (0 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌) :
    ∃ r r' : (((PBordFrGamma n n).obj (0 : ℕ)).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      (((PBordFrGamma n n).obj (0 : ℕ)).map (endVertex n 0).op).app _ r = q ∧
      (((PBordFrGamma n n).obj (0 : ℕ)).map (endVertex n 0).op).app _ r' = q' ∧
      (((PBordFrGamma n n).obj (0 : ℕ)).map (endVertex n 1).op).app _ r =
        (((PBordFrGamma n n).obj (0 : ℕ)).map (endVertex n 1).op).app _ r' := by
  let I := q.1.1
  let I' := q'.1.1
  let A : Fin n → ℝ := fun d =>
    max ((I d).a 0 (ExtSimplex.vertex 0)) ((I' d).a 0 (ExtSimplex.vertex 0))
  let B : Fin n → ℝ := fun d =>
    max ((I d).b 0 (ExtSimplex.vertex 0)) ((I' d).b 0 (ExtSimplex.vertex 0))
  have hAB : ∀ d, A d < B d := fun d =>
    max_lt (lt_max_of_lt_left ((I d).lt 0 _)) (lt_max_of_lt_right ((I' d).lt 0 _))
  let J : Fin n → IntSimplex 1 0 := fun d => intervalThen (I d) (A d) (B d) (hAB d)
    (fun s => extSimplex_zero_eq s ▸ le_max_left _ _)
    (fun s => extSimplex_zero_eq s ▸ le_max_left _ _)
  let J' : Fin n → IntSimplex 1 0 := fun d => intervalThen (I' d) (A d) (B d) (hAB d)
    (fun s => extSimplex_zero_eq s ▸ le_max_right _ _)
    (fun s => extSimplex_zero_eq s ▸ le_max_right _ _)
  have h0 : (fun d => (J d).reindex (endVertex n 0 d).toOrderHom) = I := by
    refine funext fun d => IntSimplex.ext ?_ ?_
    all_goals refine funext fun j => funext fun s => ?_
    all_goals obtain rfl := extSimplex_zero_eq s
    all_goals obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    all_goals rfl
  have h0' : (fun d => (J' d).reindex (endVertex n 0 d).toOrderHom) = I' := by
    refine funext fun d => IntSimplex.ext ?_ ?_
    all_goals refine funext fun j => funext fun s => ?_
    all_goals obtain rfl := extSimplex_zero_eq s
    all_goals obtain rfl : j = 0 := Fin.fin_one_eq_zero j
    all_goals rfl
  refine ⟨⟨(J, fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩,
    ⟨(J', fun β => β.elim0), ⟨0, fun β => β.elim0⟩, fun β => β.elim0⟩, ?_, ?_, ?_⟩
  · exact Subtype.ext (Prod.ext h0 (funext fun β => β.elim0))
  · exact Subtype.ext (Prod.ext h0' (funext fun β => β.elim0))
  · exact Subtype.ext (Prod.ext rfl (funext fun β => β.elim0))

/-- The value of a framed theory in two points at a cell. -/
def boolValue (Z : (symmMonoidalFun (PBordFrGamma n n) (boolTarget n)).core _⦋0⦌) (m : SegalGamma)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (p : (((PBordFrGamma n n).obj m).obj K) _⦋0⦌) : Bool :=
  (coherentHom.evalAt (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ) (m, K)
    p).app _ Z

/-- The values at a cell and at its image under a structure map agree. -/
theorem boolValue_map (Z : (symmMonoidalFun (PBordFrGamma n n) (boolTarget n)).core _⦋0⦌)
    {d d' : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ} (g : d ⟶ d')
    (p : (((PBordFrGamma n n).obj d.1).obj d.2) _⦋0⦌) :
    boolValue Z d'.1 d'.2 (((Functor.uncurry.obj (PBordFrGamma n n)).map g).app _ p) =
      boolValue Z d.1 d.2 p := by
  refine Eq.trans ?_ (boolTarget_evalAt_map Z g _)
  refine congrArg (fun x => (coherentNat.evalAt d' x).app (op ⦋0⦌) Z) (Prod.ext rfl ?_)
  exact congrArg (fun t => ULift.up (Quot.mk _ t)) (funext fun _ => Subsingleton.elim _ _)

/-- The values of a theory at all cells are equal. -/
theorem boolValue_eq (Z : (symmMonoidalFun (PBordFrGamma n n) (boolTarget n)).core _⦋0⦌)
    (m : SegalGamma) (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrGamma n n).obj m).obj K) _⦋0⦌)
    (q : (((PBordFrGamma n n).obj (0 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌) :
    boolValue Z m K p = boolValue Z (0 : ℕ) (op (zeroIndex n)) q := by
  let g : ((m, K) : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) ⟶ ((0 : ℕ), op (zeroIndex n)) :=
    Prod.mkHom (SegalGamma.ofFun (m := m) (m' := 0) fun _ => 0)
      (show zeroIndex n ⟶ K.unop from fun d => SimplexCategory.const _ _ 0).op
  obtain ⟨r, r', h0, h0', h1⟩ :=
    exists_common_end (((Functor.uncurry.obj (PBordFrGamma n n)).map g).app _ p) q
  have key : ∀ (e : Fin 2) (s : (((PBordFrGamma n n).obj (0 : ℕ)).obj (op fun _ => ⦋1⦌)) _⦋0⦌),
      boolValue Z (0 : ℕ) (op (zeroIndex n))
          ((((PBordFrGamma n n).obj (0 : ℕ)).map (endVertex n e).op).app _ s) =
        boolValue Z (0 : ℕ) (op fun _ => ⦋1⦌) s := by
    intro e s
    have h := boolValue_map Z (d := ((0 : ℕ), op fun _ => ⦋1⦌))
      (d' := ((0 : ℕ), op (zeroIndex n))) (Prod.mkHom (𝟙 _) (endVertex n e).op) s
    refine Eq.trans (congrArg (boolValue Z (0 : ℕ) (op (zeroIndex n))) ?_) h
    show _ = (((PBordFrGamma n n).map (@CategoryStruct.id SegalGamma _ (0 : ℕ))).app _ ≫
      ((PBordFrGamma n n).obj (0 : ℕ)).map (endVertex n e).op).app _ s
    rw [(PBordFrGamma n n).map_id]
    rfl
  rw [← boolValue_map Z g p]
  show boolValue Z (0 : ℕ) (op (zeroIndex n)) _ = _
  rw [← h0, ← h0', key 0 r, key 0 r', ← key 1 r, h1, key 1 r']

/-- A framed theory with values in two points is one of the two constant ones. -/
theorem constTheory_or (Z : (symmMonoidalFun (PBordFrGamma n n) (boolTarget n)).core _⦋0⦌) :
    Z = PBordFrGamma.constTheory n true ∨ Z = PBordFrGamma.constTheory n false := by
  let q : (((PBordFrGamma n n).obj (0 : ℕ)).obj (op (zeroIndex n))) _⦋0⦌ :=
    ⟨(fun _ => IntSimplex.unitFamily 0 0, fun β => β.elim0), ⟨0, fun β => β.elim0⟩,
      fun β => β.elim0⟩
  have h : Z = PBordFrGamma.constTheory n (boolValue Z (0 : ℕ) (op (zeroIndex n)) q) := by
    refine boolTarget_ext fun d x => ?_
    obtain ⟨p, ⟨⟨f⟩⟩⟩ := x
    refine Eq.trans (Eq.trans ?_ (boolValue_eq Z _ _ p q)) ?_
    · refine congrArg (fun x => (coherentNat.evalAt d x).app (op ⦋0⦌) Z) (Prod.ext rfl ?_)
      exact congrArg (fun t => ULift.up (Quot.mk _ t)) (funext fun _ => Subsingleton.elim _ _)
    · unfold PBordFrGamma.constTheory symmMonoidalFun.ofNatTrans
      refine Eq.trans ?_ (coherentNat.evalAt_ofNatTrans _ _ _).symm
      rfl
  rcases Bool.eq_false_or_eq_true (boolValue Z (0 : ℕ) (op (zeroIndex n)) q) with e | e
  · exact Or.inl (h.trans (congrArg _ e))
  · exact Or.inr (h.trans (congrArg _ e))

/-- An arrow out of the unit in two points is determined by its target. -/
theorem boolTarget_arrow_ext (i : Fin n) {η η' : (loopUnitArrows i (boolTarget n)) _⦋0⦌}
    (h : (loopTarget i (boolTarget n)).app _ η = (loopTarget i (boolTarget n)).app _ η') :
    η = η' := by
  have hV : PairsFacts.HasLevels (boolTarget n) fun _ => Bool := fun _ => rfl
  have := PairsFacts.mono_cellValue hV _ (LoopFibres.not_outOfUnit_id i)
  refine (mono_iff_injective _).1 (inferInstance : Mono ((PairsFacts.cellValue (boolTarget n)
    (UnitPart.outOfUnit i (morphismIndex n (i.val + 1)))
    (LoopFibres.not_outOfUnit_id i)).app (op ⦋0⦌))) ?_
  have key := fun t => ConcreteCategory.congr_hom
    (NatTrans.congr_app (PairsFacts.loopTarget_cellValue hV i) (op ⦋0⦌)) t
  exact (key η).symm.trans ((congrArg (fun t => (PairsFacts.cellValue (boolTarget n)
    (UnitPart.looped i.val (morphismIndex n i.val)) (LoopFibres.not_looped_id i)).app _ t) h).trans
      (key η'))

end CobordismSingularities
