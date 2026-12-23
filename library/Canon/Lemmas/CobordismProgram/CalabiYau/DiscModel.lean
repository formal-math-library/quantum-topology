import Canon.CobordismProgram.CalabiYau
import Canon.Lemmas.CobordismProgram.CalabiYau.CutTuple

/-!
# A round disc and its cut circle

The disc over the plane of the first two coordinates of `ℝ^∞`, tilted along the first one, is a
round disc of the noncompact part; its boundary circle may be cut in the middle of the direction
of 1-morphisms into two arcs.

## Main definitions

* `CobordismProgram.modelDisc p e`: this disc with the structure given by a point `p` of `X` and
  an orthonormal basis `e` of the fibre there, as a vertex of `roundDiscs`.
* `CobordismProgram.modelCut p e`: its boundary circle with one more cut, at `t₀ = 0`.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat Set

noncomputable section

namespace CobordismProgram

/-- The intervals of a disc: `[-4, -2] ≤ [2, 4]` in both directions. -/
def discIntervals : ∀ i, IntSimplex (cellTop.2.unop i).len 0
  | 0 => IntSimplex.constPair 0 (-4) (-2) 2 4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  | 1 => IntSimplex.constPair 0 (-4) (-2) 2 4 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)

/-- These are the intervals of a disc. -/
theorem isDiscIntervals_discIntervals : IsDiscIntervals discIntervals := by
  refine ⟨Fin.forall_fin_two.2 ⟨rfl, rfl⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · exact fun j _ => (show ∀ j : Fin 2, (![-4, 2] : Fin 2 → ℝ) j = (if (j : ℕ) = 0 then -4 else 2) ∧
      (![-2, 4] : Fin 2 → ℝ) j = if (j : ℕ) = 0 then -2 else 4 by simp [Fin.forall_fin_two]) j
  · exact fun j _ => (show ∀ j : Fin 2, (![-4, 2] : Fin 2 → ℝ) j = (if (j : ℕ) = 0 then -4 else 2) ∧
      (![-2, 4] : Fin 2 → ℝ) j = if (j : ℕ) = 0 then -2 else 4 by simp [Fin.forall_fin_two]) j

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p))

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E] in
/-- The points of the graph surface of the tilted times, as round points. -/
theorem graphPoint_eq_roundPoint (s : ExtSimplex 0) (w a : Fin 2 → ℝ) :
    ((((extendZero 2 w, tiltTimes w, s), (extendZero 2 a, fderiv ℝ tiltTimes w a)),
        TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p (a 0 • e 0 + a 1 • e 1)) :
      GraphInf (EuclideanSpace ℝ (Fin 2)) E 2 0) =
      roundPoint E coordPair ![1, 0] p e s w a := by
  rw [fderiv_tiltTimes, extendZero_two, extendZero_two]
  simp [roundPoint, tiltTimes]

/-- The disc as a tuple. -/
def discTuple : StableStrTuple (EuclideanSpace ℝ (Fin 2)) E 2 2 1
    (fun i => (cellTop.2.unop i).len) 0 :=
  discTupleOf isDiscIntervals_discIntervals p e

/-- The triples of the disc: the round points of radius less than two. -/
theorem mem_discTuple_iff (β : Fin 1) (z : GraphInf (EuclideanSpace ℝ (Fin 2)) E (1 + 1) 0) :
    z ∈ (discTuple p e).1.2 β ↔ ∃ (s : ExtSimplex 0) (w a : Fin 2 → ℝ),
      w 0 ^ 2 + w 1 ^ 2 < 4 ∧ z = roundPoint E coordPair ![1, 0] p e s w a := by
  refine (mem_discTupleOf_iff isDiscIntervals_discIntervals p e β z).trans
    (exists₃_congr fun s w a => and_congr_right fun _ => ?_)
  rw [← graphPoint_eq_roundPoint p e s w a]

/-- Every component of every cell of the disc reaches the lower cut. -/
theorem isNoncompactTuple_discTuple : IsNoncompactTuple (discTuple p e) :=
  isNoncompactTuple_discTupleOf isDiscIntervals_discIntervals p e

/-- The two coordinate vectors are orthonormal. -/
theorem isOrthonormalPair_coordPair : IsOrthonormalPair coordPair :=
  ⟨2, fun i r hr => if_neg (by omega), fun i j => by
    fin_cases i <;> fin_cases j <;> simp [coordPair]⟩

/-- The disc is a family of round discs. -/
theorem isRoundDiscFamily_discTuple :
    IsRoundDiscFamily E (discTuple p e).1.1 ((discTuple p e).1.2 (0 : Fin 1)) := by
  refine ⟨isDiscIntervals_discIntervals.2, fun s => ⟨coordPair, ![1, 0], p, e,
    isOrthonormalPair_coordPair, by simp, e.orthonormal, fun z hz => ?_⟩⟩
  refine (mem_discTuple_iff p e 0 z).trans ⟨?_, ?_⟩
  · rintro ⟨s', w, a, hw, rfl⟩
    obtain rfl : s' = s := hz
    exact ⟨w, a, hw, rfl⟩
  · rintro ⟨w, a, hw, rfl⟩
    exact ⟨s, w, a, hw, rfl⟩

/-- The disc as a round disc. -/
def modelDisc : (roundDiscs E : SSet.{0}) _⦋0⦌ :=
  ⟨⟨discTuple p e, isNoncompactTuple_discTuple p e⟩, isRoundDiscFamily_discTuple p e⟩

/-- The cut circle as a pair of composable 1-morphisms. -/
def modelCut : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌ :=
  ⟨cutTuple p e, isNoncompactTuple_of_eq_zero rfl _⟩

/-- The composite of the two arcs is the boundary circle of the disc. -/
theorem modelCut_comp :
    (((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ (modelCut p e) =
      ((discFace E 0).app ⟨(1, none), Or.inl rfl⟩).app _ (modelDisc p e) := by
  have hface : (discFace E 0).app ⟨(1, none), Or.inl rfl⟩ = (roundDiscs E).ι ≫
      (Functor.uncurry.obj (ncPart E)).map
        (topHom ((some 0 : Ends), (⟨(1, none), Or.inl rfl⟩ : UnitalArrowShape))) := by
    show (_ ≫ _) ≫ (Functor.uncurry.obj (ncPart E)).map (𝟙 _) = _
    rw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  rw [hface]
  refine Subtype.ext (Subtype.ext (Prod.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    (funext fun (β : Fin 1) => Set.ext fun z => ?_)))
  · refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_) <;>
      · revert j
        exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · refine IntSimplex.ext (funext fun j => ?_) (funext fun j => ?_) <;>
      · revert j
        exact fun j => by obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _; rfl
  have hcut : z ∈ (cutTuple p e).1.2 β ↔ ∃ (w a : Fin 2 → ℝ) (s : ExtSimplex 0),
      (tiltTimes w, s) ∈ boxFamily cutIntervals ∧
        z = ((((extendZero 2 w, tiltTimes w, s), (extendZero 2 a, fderiv ℝ tiltTimes w a)),
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p (a 0 • e 0 + a 1 • e 1))) :=
    StrSimplex.mem_graphInf_graphSurface isCutGraph_cut p e z
  obtain rfl : β = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  constructor
  · rintro ⟨hz, hbox⟩
    refine ⟨Set.mem_iUnion.2 ⟨(0 : Fin 1), Set.mem_iUnion.2 ⟨rfl, ?_⟩⟩, ?_⟩
    · obtain ⟨w, a, s, hb, rfl⟩ := hcut.1 hz
      refine (mem_discTuple_iff p e 0 _).2 ⟨s, w, a, ?_, graphPoint_eq_roundPoint p e s w a⟩
      have h : -4 < -(w 0 ^ 2 + w 1 ^ 2) := (hb 1).1
      linarith
    · exact Fin.forall_fin_two.2 ⟨hbox 0, hbox 1⟩
  · rintro ⟨hz, hbox⟩
    obtain ⟨β', hz⟩ := Set.mem_iUnion.1 hz
    obtain ⟨-, hz⟩ := Set.mem_iUnion.1 hz
    obtain ⟨s, w, a, -, rfl⟩ := (mem_discTuple_iff p e β' z).1 hz
    have hb : (tiltTimes w, s) ∈ boxFamily cutIntervals := by
      have he : (roundPoint E coordPair ![1, 0] p e s w a).1.1.2.1 = tiltTimes w := by
        simp [roundPoint, tiltTimes]
      rw [← he]
      exact Fin.forall_fin_two.2 ⟨hbox 0, hbox 1⟩
    exact ⟨hcut.2 ⟨w, a, s, hb, (graphPoint_eq_roundPoint p e s w a).symm⟩,
      Fin.forall_fin_two.2 ⟨hbox 0, hbox 1⟩⟩

/-- The two arcs meet: the middle of the cut is not empty. -/
theorem modelCut_middle_nonempty :
    (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E
      (((((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
          zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ (modelCut p e)).1.1.2 (0 : Fin 1))).Nonempty := by
  let s : ExtSimplex 0 := ExtSimplex.vertex 0
  refine ⟨_, _, ⟨(StrSimplex.mem_graphInf_graphSurface isCutGraph_cut p e _).2
    ⟨![0, 3 / 2], 0, s, ?_, rfl⟩, ?_⟩, rfl⟩
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show (-4 : ℝ) < 0 ∧ (0 : ℝ) < 4
      norm_num
    · show -4 < -((0 : ℝ) ^ 2 + (3 / 2) ^ 2) ∧ -((0 : ℝ) ^ 2 + (3 / 2) ^ 2) < -2
      norm_num
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show (-1 : ℝ) < 0 ∧ (0 : ℝ) < 1
      norm_num
    · show -4 < -((0 : ℝ) ^ 2 + (3 / 2) ^ 2) ∧ -((0 : ℝ) ^ 2 + (3 / 2) ^ 2) < -2
      norm_num

/-- The cut of the model circle at the time `0` is into hemispheres: the first factor has the
times at most `0`, the second those at least `0`. -/
theorem modelCut_hemispheres :
    ∀ q ∈ cutSide E (modelCut p e) 1,
      (q.2.1 0 ≤ 0 → q ∈ cutSide E (modelCut p e) 2) ∧
        (0 ≤ q.2.1 0 → q ∈ cutSide E (modelCut p e) 0) := by
  rintro _ ⟨g, ⟨hg, hbox⟩, rfl⟩
  refine ⟨fun h => ⟨g, ⟨hg, Fin.forall_fin_two.2 ⟨⟨(hbox 0).1, ?_⟩, hbox 1⟩⟩, rfl⟩,
    fun h => ⟨g, ⟨hg, Fin.forall_fin_two.2 ⟨⟨?_, (hbox 0).2⟩, hbox 1⟩⟩, rfl⟩⟩
  · show g.1.1.2.1 0 < (1 : ℝ)
    linarith
  · show (-1 : ℝ) < g.1.1.2.1 0
    linarith

end CobordismProgram
