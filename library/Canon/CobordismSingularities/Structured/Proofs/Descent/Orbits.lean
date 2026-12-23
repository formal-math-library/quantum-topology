import Canon.CobordismLow.Structured.Proofs.Frames.OrbitsOver

/-!
# Orbits of a diagram and frames over a part of the base

Let the orthogonal group act on the values of a diagram `F` of spaces and on a space `P`, and let
`π : P → X` be invariant.  The orbits of the pairs of a simplex of `F` and a simplex of `P` whose
projection lies in a subcomplex of the simplices of `X` form a subdiagram of all orbits.  For the
framed bordisms these are the orbits of `CobordismLow.pointOrbitsOver`.

## Main definitions

* `CobordismSingularities.Descent.orbitsOver F π R`: the orbits of pairs over `R`.

## Main results

* `CobordismSingularities.Descent.mem_orbitsOver_mk`: membership is read on any representative.
* `CobordismSingularities.Descent.orbitsOver_sup`, `orbitsOver_inf`, `orbitsOver_iSup`,
  `orbitsOver_top`: unions and intersections.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLow

namespace CobordismSingularities.Descent

variable {N d : ℕ} (F : Local.Diagram N)
  [∀ i, ModObj (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.obj i)]
  [∀ (i j : Local.Index N) (f : i ⟶ j),
    IsModHom (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) (F.map f)]
  {P X : Type} [TopologicalSpace P] [TopologicalSpace X]
  [MulAction (Matrix.orthogonalGroup (Fin d) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin d) ℝ) P] (π : C(P, X))

/-- The diagram of orbits of the pairs of a simplex of `F` and a simplex of `P`. -/
noncomputable abbrev orbits (P : Type) [TopologicalSpace P]
    [MulAction (Matrix.orthogonalGroup (Fin d) ℝ) P]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin d) ℝ) P] : Local.Diagram N :=
  PairOrbit.diagram (extComplex (Matrix.orthogonalGroup (Fin d) ℝ)) F (extComplex P)

/-- The orbits of the pairs of a simplex of `F` and a simplex of `P` over `R`. -/
noncomputable def orbitsOver (R : (extComplex X).Subcomplex) :
    Local.Sub (orbits (d := d) F P) :=
  Local.Sub.ofMem
    (fun {i l} z => ∃ (x : (F.obj i).obj l) (u : (extComplex P).obj l),
      z = Quot.mk _ (x, u) ∧ u ∈ (simplicesOver π R).obj l)
    (by
      rintro i l l' f _ ⟨x, u, rfl, hu⟩
      exact ⟨_, _, rfl, (simplicesOver π R).map f hu⟩)
    (by
      rintro i j a l _ ⟨x, u, rfl, hu⟩
      exact ⟨_, u, rfl, hu⟩)

/-- The orbits over a smaller subcomplex are fewer. -/
theorem orbitsOver_mono {R R' : (extComplex X).Subcomplex} (h : R ≤ R') :
    orbitsOver (d := d) F π R ≤ orbitsOver F π R' := by
  rintro i l _ ⟨x, u, rfl, hu⟩
  exact ⟨x, u, rfl, h l hu⟩

/-- Every orbit lies over the whole base. -/
theorem orbitsOver_top : orbitsOver (d := d) F π ⊤ = Local.Sub.full (orbits F P) := by
  refine le_antisymm (fun _ _ _ _ => trivial) fun i l z _ => ?_
  induction z using Quot.ind with
  | _ w => exact ⟨w.1, w.2, rfl, trivial⟩

/-- The orbits over a union of two subcomplexes. -/
theorem orbitsOver_sup (R R' : (extComplex X).Subcomplex) :
    orbitsOver (d := d) F π (R ⊔ R') =
      Local.Sub.union (orbitsOver F π R) (orbitsOver F π R') := by
  refine le_antisymm ?_ ?_
  · rintro i l _ ⟨x, u, rfl, hu | hu⟩
    · exact Or.inl ⟨x, u, rfl, hu⟩
    · exact Or.inr ⟨x, u, rfl, hu⟩
  · exact fun i l z h => h.elim (fun h => orbitsOver_mono F π le_sup_left z h)
      fun h => orbitsOver_mono F π le_sup_right z h

/-- The orbits over the union of a family of subcomplexes. -/
theorem orbitsOver_iSup {ι : Type*} (R : ι → (extComplex X).Subcomplex) :
    orbitsOver (d := d) F π (⨆ a, R a) = Local.Sub.iUnion fun a => orbitsOver F π (R a) := by
  refine le_antisymm ?_ ?_
  · rintro i l _ ⟨x, u, rfl, hu⟩
    have hu' : π.comp (show C(ExtSimplex l.unop.len, P) from u) ∈ (⨆ a, R a).obj l := hu
    rw [Subfunctor.iSup_obj] at hu'
    obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hu'
    exact ⟨a, x, u, rfl, ha⟩
  · rintro i l z ⟨a, h⟩
    exact orbitsOver_mono F π (le_iSup R a) z h

variable {F π} (hπ : ∀ (g : Matrix.orthogonalGroup (Fin d) ℝ) p, π (g • p) = π p)

include hπ

/-- An orbit lies over `R` when the second entry of any representative does. -/
theorem mem_orbitsOver_mk {R : (extComplex X).Subcomplex} {i : Local.Index N}
    {l : SimplexCategoryᵒᵖ} (x : (F.obj i).obj l) (u : (extComplex P).obj l) :
    (orbitsOver (d := d) F π R).Mem (d := i) (l := l) (Quot.mk _ (x, u)) ↔
      π.comp (show C(ExtSimplex l.unop.len, P) from u) ∈ R.obj l := by
  refine ⟨?_, fun h => ⟨x, u, rfl, h⟩⟩
  rintro ⟨x', u', e, hu⟩
  have key := congrArg (Quot.lift (fun z => π.comp (show C(ExtSimplex l.unop.len, P) from z.2))
    (by
      rintro z w ⟨g, rfl⟩
      exact (ContinuousMap.ext fun s => hπ _ _).symm)) e
  exact Eq.mpr (congrArg (· ∈ R.obj l) key) hu

/-- The orbits over an intersection of two subcomplexes. -/
theorem orbitsOver_inf (R R' : (extComplex X).Subcomplex) :
    orbitsOver (d := d) F π (R ⊓ R') =
      Local.Sub.inter (orbitsOver F π R) (orbitsOver F π R') := by
  refine le_antisymm (fun i l z h => ⟨orbitsOver_mono F π inf_le_left z h,
    orbitsOver_mono F π inf_le_right z h⟩) ?_
  rintro i l _ ⟨⟨x, u, rfl, hu⟩, h⟩
  exact ⟨x, u, rfl, hu, (mem_orbitsOver_mk hπ x u).1 h⟩

end CobordismSingularities.Descent
