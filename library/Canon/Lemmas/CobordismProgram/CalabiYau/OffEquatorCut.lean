import Canon.Lemmas.CobordismProgram.CalabiYau.DiscModel
import Canon.Lemmas.CobordismProgram.CalabiYau.SideTuple

/-!
# Cuts of the model circle away from the equator

The boundary circle of the model disc may be cut over a middle interval `(a, 3/4)` of the times
with `0 ≤ a`: the composite of the two sides is again the circle and the middle is not empty, but
no point of it has time `0`, so the two sides are a long and a short arc, no hemispheres.  For
`a = 1/4` the middle is about the time `1/2`.  For `a = 0` it begins at the equator, which it
misses: the long side has all negative times, the short one all positive times, and only the
equator is not in both.

## Main definitions

* `CobordismProgram.sideCut ha ha' p e`: this cut.
* `CobordismProgram.offEquatorCut p e`: the cut about the time `1/2`.
* `CobordismProgram.equatorEndCut p e`: the cut whose middle begins at the equator.

## Main results

* `CobordismProgram.sideCut_comp`: its composite is the circle.
* `CobordismProgram.sideCut_middle_nonempty`: its middle is not empty.
* `CobordismProgram.sideCut_middle_pos`: the times of its middle are positive.
* `CobordismProgram.equatorEndCut_sides`: the sides of the cut that begins at the equator.
-/

open CategoryTheory Opposite Simplicial Bundle HigherBord HigherCat Set

noncomputable section

namespace CobordismProgram

variable {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {a : ℝ} (ha : 0 ≤ a) (ha' : a < 3 / 4) (p : X) (e : OrthonormalBasis (Fin 2) ℝ (E p))

/-- The model circle cut over the middle `(a, 3/4)`, as a composable pair of 1-morphisms. -/
def sideCut : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌ :=
  ⟨sideCutTuple ha ha' p e, isNoncompactTuple_of_eq_zero rfl _⟩

/-- The composite of the two sides is the boundary circle of the model disc. -/
theorem sideCut_comp :
    (((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ (sideCut ha ha' p e) =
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
  have hcut : z ∈ (sideCut ha ha' p e).1.1.2 β ↔ ∃ (w a : Fin 2 → ℝ) (s : ExtSimplex 0),
      (tiltTimes w, s) ∈ boxFamily (sideIntervals ha ha') ∧
        z = ((((extendZero 2 w, tiltTimes w, s), (extendZero 2 a, fderiv ℝ tiltTimes w a)),
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) p (a 0 • e 0 + a 1 • e 1))) :=
    StrSimplex.mem_graphInf_graphSurface (isCutGraph_side ha ha') p e z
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
    have hb : (tiltTimes w, s) ∈ boxFamily (sideIntervals ha ha') := by
      have he : (roundPoint E coordPair ![1, 0] p e s w a).1.1.2.1 = tiltTimes w := by
        simp [roundPoint, tiltTimes]
      rw [← he]
      exact Fin.forall_fin_two.2 ⟨hbox 0, hbox 1⟩
    exact ⟨hcut.2 ⟨w, a, s, hb, (graphPoint_eq_roundPoint p e s w a).symm⟩,
      Fin.forall_fin_two.2 ⟨hbox 0, hbox 1⟩⟩

/-- The sides of the cut meet. -/
theorem sideCut_middle_nonempty :
    (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E
      (((((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
          zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ (sideCut ha ha' p e)).1.1.2
            (0 : Fin 1))).Nonempty := by
  obtain ⟨t, ht, ht'⟩ := exists_between ha'
  have h : t ^ 2 < 3 / 4 * (3 / 4) := by nlinarith
  refine ⟨_, _, ⟨(StrSimplex.mem_graphInf_graphSurface (isCutGraph_side ha ha') p e _).2
    ⟨![t, 3 / 2], 0, ExtSimplex.vertex 0, ?_, rfl⟩, ?_⟩, rfl⟩
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show (-4 : ℝ) < t ∧ t < 4
      constructor <;> linarith
    · show -4 < -(t ^ 2 + (3 / 2) ^ 2) ∧ -(t ^ 2 + (3 / 2 : ℝ) ^ 2) < -2
      constructor <;> nlinarith
  · refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · show a < t ∧ t < 3 / 4
      exact ⟨ht, ht'⟩
    · show -4 < -(t ^ 2 + (3 / 2) ^ 2) ∧ -(t ^ 2 + (3 / 2 : ℝ) ^ 2) < -2
      constructor <;> nlinarith

/-- The middle has positive times, so none of its points is on the equator. -/
theorem sideCut_middle_pos :
    ∀ z ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E
      (((((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
          zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ (sideCut ha ha' p e)).1.1.2 (0 : Fin 1)),
      0 < z.2.1 0 := by
  rintro _ ⟨g, ⟨-, hbox⟩, rfl⟩
  have h : a < g.1.1.2.1 0 := (hbox 0).1
  linarith

/-- The model circle cut at the time `1/2`, with middle `(1/4, 3/4)`. -/
abbrev offEquatorCut : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌ :=
  sideCut (a := 1 / 4) (by norm_num) (by norm_num) p e

/-- The composite of the two sides is the boundary circle of the model disc. -/
theorem offEquatorCut_comp :
    (((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.δ 1 :
          (fun _ : Fin 1 => (⦋1⦌ : SimplexCategory)) ⟶ fun _ => ⦋2⦌))).app _ (offEquatorCut p e) =
      ((discFace E 0).app ⟨(1, none), Or.inl rfl⟩).app _ (modelDisc p e) :=
  sideCut_comp _ _ p e

/-- The sides of the cut at the time `1/2` meet. -/
theorem offEquatorCut_middle_nonempty :
    (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E
      (((((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
          zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ (offEquatorCut p e)).1.1.2 (0 : Fin 1))).Nonempty :=
  sideCut_middle_nonempty _ _ p e

/-- The middle of the cut at the time `1/2` has positive times. -/
theorem offEquatorCut_middle_pos :
    ∀ z ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E
      (((((oneDimensional E).obj (1 : ℕ)).map
        (Quiver.Hom.op (fun _ => SimplexCategory.const ⦋0⦌ ⦋2⦌ 1 :
          zeroIndex 1 ⟶ fun _ => ⦋2⦌))).app _ (offEquatorCut p e)).1.1.2 (0 : Fin 1)),
      0 < z.2.1 0 :=
  sideCut_middle_pos _ _ p e

/-- The model circle cut with middle `(0, 3/4)`, which begins at the equator. -/
abbrev equatorEndCut : (((oneDimensional E).obj (1 : ℕ)).obj (op fun _ => ⦋2⦌)) _⦋0⦌ :=
  sideCut (a := 0) le_rfl (by norm_num) p e

/-- At the cut that begins at the equator the first side has every negative time and the second
every positive one: only the equator is missing from one of them. -/
theorem equatorEndCut_sides :
    ∀ q ∈ cutSide E (equatorEndCut p e) 1,
      (q.2.1 0 < 0 → q ∈ cutSide E (equatorEndCut p e) 2) ∧
        (0 < q.2.1 0 → q ∈ cutSide E (equatorEndCut p e) 0) := by
  rintro _ ⟨g, ⟨hg, hbox⟩, rfl⟩
  refine ⟨fun h => ⟨g, ⟨hg, Fin.forall_fin_two.2 ⟨⟨(hbox 0).1, ?_⟩, hbox 1⟩⟩, rfl⟩,
    fun h => ⟨g, ⟨hg, Fin.forall_fin_two.2 ⟨⟨?_, (hbox 0).2⟩, hbox 1⟩⟩, rfl⟩⟩
  · show g.1.1.2.1 0 < (3 / 4 : ℝ)
    linarith
  · show (0 : ℝ) < g.1.1.2.1 0
    exact h

end CobordismProgram
