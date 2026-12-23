import Canon.HigherCat.Looping
import Canon.Lemmas.Bordism.Higher.Cap
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Bordism.Higher.GaussStructure
import Canon.Lemmas.Bordism.Higher.StrGammaEmpty

/-!
# Morphisms of bordisms cut along one direction, for tests

The level reached by looping once from the zero index is the level `1`, so that a structured
simplex with two intervals in the one direction gives a morphism.  The circle, the cup and the
cap, the latter two with their Gauss structures, are examples.

## Main definitions

* `HigherBord.TopLevel.ofVertex q`: a vertex of the level `1` as a morphism.
* `HigherBord.TopLevel.circle`, `HigherBord.TopLevel.cup`, `HigherBord.TopLevel.cap`: the examples.
-/

open CategoryTheory Opposite Simplicial Bundle HigherCat

namespace HigherBord.TopLevel

variable {n : ℕ} {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- Looping once from the zero index gives the level `1`. -/
theorem loopIndex_one_eq :
    NUpleSimplicialSpace.loopIndex 1 (zeroIndex 0) = fun _ : Fin (0 + 1) => ⦋1⦌ := by
  funext i
  rw [Fin.fin_one_eq_zero i]
  rfl

/-- A vertex of the level `1` as a morphism of the bordisms cut along one direction. -/
def ofVertex
    (q : (((PBordStrGamma F E n (0 + 1)).obj (1 : ℕ)).obj
      (op fun _ : Fin (0 + 1) => ⦋1⦌)) _⦋0⦌) :
    ((((PBordStrGamma F E n (0 + 1)).obj (1 : ℕ)).obj
      (op (NUpleSimplicialSpace.loopIndex 1 (zeroIndex 0))))) _⦋0⦌ :=
  loopIndex_one_eq.symm ▸ q

/-- Passing to a morphism keeps the manifold and the ends of the two intervals. -/
theorem ofVertex_spec
    (q : (((PBordStrGamma F E n (0 + 1)).obj (1 : ℕ)).obj
      (op fun _ : Fin (0 + 1) => ⦋1⦌)) _⦋0⦌) :
    GraphInf.support F E ((ofVertex q).1.2 0) = GraphInf.support F E (q.1.2 0) ∧
      (∀ s, ((ofVertex q).1.1 0).b 0 s = (q.1.1 0).b 0 s) ∧
        ∀ s, ((ofVertex q).1.1 0).a (Fin.last _) s = (q.1.1 0).a (Fin.last _) s := by
  suffices h : ∀ (K : Fin (0 + 1) → SimplexCategory) (hK : (fun _ => ⦋1⦌) = K),
      GraphInf.support F E
          ((hK ▸ q : (((PBordStrGamma F E n (0 + 1)).obj (1 : ℕ)).obj (op K)) _⦋0⦌).1.2 0) =
        GraphInf.support F E (q.1.2 0) ∧
      (∀ s, ((hK ▸ q : (((PBordStrGamma F E n (0 + 1)).obj (1 : ℕ)).obj (op K)) _⦋0⦌).1.1 0).b 0 s =
          (q.1.1 0).b 0 s) ∧
        ∀ s, ((hK ▸ q : (((PBordStrGamma F E n (0 + 1)).obj (1 : ℕ)).obj (op K)) _⦋0⦌).1.1 0).a
          (Fin.last _) s = (q.1.1 0).a (Fin.last _) s from
    h _ loopIndex_one_eq.symm
  rintro K rfl
  exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- A structured simplex with two intervals in the one direction, as a vertex of the level
`1`. -/
def vertexOf {r : ℕ} (σ : StrSimplex F E r n (0 + 1) (fun _ => 1) 0) :
    (((PBordStrGamma F E n (0 + 1)).obj (1 : ℕ)).obj (op fun _ : Fin (0 + 1) => ⦋1⦌)) _⦋0⦌ :=
  ⟨(σ.I, fun _ => σ.graphInf), ⟨r, fun _ => ⟨σ, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The manifold of the morphism of a structured simplex. -/
theorem support_ofVertex_vertexOf {r : ℕ} (σ : StrSimplex F E r n (0 + 1) (fun _ => 1) 0) :
    GraphInf.support F E ((ofVertex (vertexOf σ)).1.2 0) = Total.toInf '' σ.M :=
  ((ofVertex_spec _).1).trans σ.image_graphInf

/-- The circle as a morphism. -/
noncomputable def circle :
    ((((PBordStrGamma (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 (0 + 1)).obj (1 : ℕ)).obj
        (op (NUpleSimplicialSpace.loopIndex 1 (zeroIndex 0))))) _⦋0⦌ :=
  ofVertex (vertexOf StrSimplex.circle)

/-- The cup with its Gauss structure, as a morphism. -/
noncomputable def cup :
    ((((PBordStrGamma (EuclideanSpace ℝ (Fin 1))
      (RealGrassmannian.Tautological 1 (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) 1 (0 + 1)).obj
        (1 : ℕ)).obj (op (NUpleSimplicialSpace.loopIndex 1 (zeroIndex 0))))) _⦋0⦌ :=
  ofVertex (vertexOf PBordSimplex.cup.gaussStr)

/-- The first and the last of the four intervals of the cap. -/
def outerIntervals : Fin 1 → (Fin (1 + 1) →o Fin (3 + 1)) := fun _ =>
  ⟨![0, 3], fun i j h => by fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | decide⟩

/-- The cap over its first and its last interval with its Gauss structure, as a morphism. -/
noncomputable def cap :
    ((((PBordStrGamma (EuclideanSpace ℝ (Fin 1))
      (RealGrassmannian.Tautological 1 (EuclideanSpace ℝ (Fin 1 ⊕ Fin 1))) 1 (0 + 1)).obj
        (1 : ℕ)).obj (op (NUpleSimplicialSpace.loopIndex 1 (zeroIndex 0))))) _⦋0⦌ :=
  ofVertex (vertexOf ((PBordSimplex.exists_cap.choose).gaussStr.reindex outerIntervals))

/-- The circle lies strictly between its two intervals. -/
theorem circle_between {y : TotalInf (0 + 1) 0}
    (hy : y ∈ GraphInf.support _ _ (circle.1.2 0)) :
    (circle.1.1 0).b 0 (ExtSimplex.vertex 0) < y.2.1 0 ∧
      y.2.1 0 < (circle.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0) := by
  rw [circle, support_ofVertex_vertexOf] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [circle, (ofVertex_spec _).2.1, (ofVertex_spec _).2.2]
  obtain ⟨h₁, h₂⟩ := circleSet_height (show x ∈ circleSet from hx)
  change cupIntervals.b 0 _ < x.2.1 0 ∧ x.2.1 0 < cupIntervals.a 1 _
  simp only [cupIntervals_a, cupIntervals_b, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith, by linarith⟩

/-- The cup reaches into its last interval and stays above its first one. -/
theorem cup_ends :
    (∀ y ∈ GraphInf.support _ _ (cup.1.2 0),
      (cup.1.1 0).b 0 (ExtSimplex.vertex 0) < y.2.1 0) ∧
      ∃ y ∈ GraphInf.support _ _ (cup.1.2 0),
        ¬ y.2.1 0 < (cup.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0) := by
  rw [cup, support_ofVertex_vertexOf, (ofVertex_spec _).2.1, (ofVertex_spec _).2.2]
  change (∀ y ∈ Total.toInf '' cupSet, cupIntervals.b 0 _ < y.2.1 0) ∧
    ∃ y ∈ Total.toInf '' cupSet, ¬ y.2.1 0 < cupIntervals.a 1 _
  simp only [cupIntervals_a, cupIntervals_b, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change (1 / 4 : ℝ) < x.2.1 0
    nlinarith [hx.1, sq_nonneg (x.1 0)]
  · let x : Total 1 1 0 := (fun _ => 2 / 5, fun _ => 41 / 50, ExtSimplex.vertex 0)
    refine ⟨x.toInf, ⟨x, ⟨by norm_num [x], by norm_num [x]⟩, rfl⟩, ?_⟩
    change ¬ (41 / 50 : ℝ) < 3 / 4
    norm_num

/-- The cap reaches into its first interval and stays below its last one. -/
theorem cap_ends :
    (∀ y ∈ GraphInf.support _ _ (cap.1.2 0),
      y.2.1 0 < (cap.1.1 0).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      ∃ y ∈ GraphInf.support _ _ (cap.1.2 0),
        ¬ (cap.1.1 0).b 0 (ExtSimplex.vertex 0) < y.2.1 0 := by
  have hI := PBordSimplex.exists_cap.choose_spec.1
  have hM := PBordSimplex.exists_cap.choose_spec.2
  rw [cap, support_ofVertex_vertexOf, (ofVertex_spec _).2.1, (ofVertex_spec _).2.2]
  change (∀ y ∈ (_ : Set (TotalInf 1 0)), y.2.1 0 < (PBordSimplex.exists_cap.choose.I 0).a 3 _) ∧
    ∃ y ∈ (_ : Set (TotalInf 1 0)), ¬ (PBordSimplex.exists_cap.choose.I 0).b 0 _ < y.2.1 0
  rw [hI]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hx' : (x.1, x.2.1) ∈ capSet := (congrArg (x ∈ ·) hM).mp hx.1
    change x.2.1 0 < (6 : ℝ)
    nlinarith [hx'.1, sq_nonneg (x.1 0)]
  · let x : Total 1 1 0 := (fun _ => 1, fun _ => 1 / 2, ExtSimplex.vertex 0)
    have hxM : x ∈ PBordSimplex.exists_cap.choose.M :=
      (congrArg (x ∈ ·) hM).mpr ⟨by norm_num [x], by norm_num [x]⟩
    refine ⟨x.toInf, ⟨x, ⟨hxM, fun i => ?_⟩, rfl⟩, ?_⟩
    · change ((PBordSimplex.exists_cap.choose.I i).a 0 _ < x.2.1 i ∧
        x.2.1 i < (PBordSimplex.exists_cap.choose.I i).b 3 _)
      rw [hI]
      norm_num [x, show (![1, 3, 5, 7] : Fin 4 → ℝ) 3 = 7 from rfl]
    · change ¬ (1 : ℝ) < 1 / 2
      norm_num

end HigherBord.TopLevel
