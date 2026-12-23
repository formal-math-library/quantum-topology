import Canon.CobordismLow.Structured.Proofs.Assembly.Glue
import Canon.CobordismLow.Structured.Proofs.Frames.Orbits
import Canon.CobordismLow.Structured.Proofs.SmallSimplices.OpenCover
import Canon.Lemmas.CobordismLow.Equivariant.StableSubcomplex

/-!
# Orbits of frames over a part of the base

For an invariant map `π : P → X`, such as the projection of a frame bundle, the orbits of the
pairs of a framed bordism and a simplex of `P` whose projection lies in a given subcomplex of the
simplices of `X` form a subdiagram of all orbits.

## Main definitions

* `CobordismLow.simplicesOver π R`: the simplices of `P` projecting into `R`.
* `CobordismLow.pointOrbitsOver π R`: the orbits of pairs over `R`.

## Main results

* `CobordismLow.mem_pointOrbitsOver_mk`: membership is read on any representative.
* `CobordismLow.pointOrbitsOver_sup`, `CobordismLow.pointOrbitsOver_inf`,
  `CobordismLow.pointOrbitsOver_iSup`, `CobordismLow.pointOrbitsOver_top`: unions and
  intersections.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherBord

namespace CobordismLow

attribute [local instance] framedBordModObj framedBordIsModHom

variable {n : ℕ} {P X : Type} [TopologicalSpace P] [TopologicalSpace X]

/-- The simplices of `P` whose projection lies in `R`. -/
def simplicesOver (π : C(P, X)) (R : (extComplex X).Subcomplex) : (extComplex P).Subcomplex :=
  R.preimage (extSing.map π)

/-- A simplex lies over `R` when its projection lies in `R`. -/
theorem mem_simplicesOver {π : C(P, X)} {R : (extComplex X).Subcomplex} {c : SimplexCategoryᵒᵖ}
    {u : C(ExtSimplex c.unop.len, P)} :
    u ∈ (simplicesOver π R).obj c ↔ π.comp u ∈ R.obj c :=
  Iff.rfl

variable [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
  [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P]

variable (π : C(P, X))

/-- The orbits of the pairs of a framed bordism and a simplex of `P` over `R`. -/
noncomputable def pointOrbitsOver (R : (extComplex X).Subcomplex) :
    Local.Sub (pointOrbits (n := n) P) :=
  Local.Sub.ofMem
    (fun {d l} z => ∃ (x : ((Functor.uncurry.obj (PBordFrGamma n n)).obj d).obj l)
      (u : (extComplex P).obj l), z = Quot.mk _ (x, u) ∧ u ∈ (simplicesOver π R).obj l)
    (by
      rintro d l l' f _ ⟨x, u, rfl, hu⟩
      exact ⟨_, _, rfl, (simplicesOver π R).map f hu⟩)
    (by
      rintro d d' a l _ ⟨x, u, rfl, hu⟩
      exact ⟨_, u, rfl, hu⟩)

/-- The orbits over a smaller subcomplex are fewer. -/
theorem pointOrbitsOver_mono {R R' : (extComplex X).Subcomplex} (h : R ≤ R') :
    pointOrbitsOver (n := n) π R ≤ pointOrbitsOver π R' := by
  rintro d l _ ⟨x, u, rfl, hu⟩
  exact ⟨x, u, rfl, h l hu⟩

/-- Every orbit lies over the whole base. -/
theorem pointOrbitsOver_top :
    pointOrbitsOver (n := n) π ⊤ = Local.Sub.full (pointOrbits P) := by
  refine le_antisymm (fun _ _ _ _ => trivial) fun d l z _ => ?_
  induction z using Quot.ind with
  | _ w => exact ⟨w.1, w.2, rfl, trivial⟩

/-- The orbits over a union of two subcomplexes. -/
theorem pointOrbitsOver_sup (R R' : (extComplex X).Subcomplex) :
    pointOrbitsOver (n := n) π (R ⊔ R') =
      Local.Sub.union (pointOrbitsOver π R) (pointOrbitsOver π R') := by
  refine le_antisymm ?_ ?_
  · rintro d l _ ⟨x, u, rfl, hu | hu⟩
    · exact Or.inl ⟨x, u, rfl, hu⟩
    · exact Or.inr ⟨x, u, rfl, hu⟩
  · exact fun d l z h => h.elim (fun h => pointOrbitsOver_mono π le_sup_left z h)
      fun h => pointOrbitsOver_mono π le_sup_right z h

/-- The orbits over the union of a family of subcomplexes. -/
theorem pointOrbitsOver_iSup {ι : Type*} (R : ι → (extComplex X).Subcomplex) :
    pointOrbitsOver (n := n) π (⨆ i, R i) =
      Local.Sub.iUnion fun i => pointOrbitsOver π (R i) := by
  refine le_antisymm ?_ ?_
  · rintro d l _ ⟨x, u, rfl, hu⟩
    have hu' : π.comp (show C(ExtSimplex l.unop.len, P) from u) ∈ (⨆ i, R i).obj l := hu
    rw [Subfunctor.iSup_obj] at hu'
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hu'
    exact ⟨i, x, u, rfl, hi⟩
  · rintro d l z ⟨i, h⟩
    exact pointOrbitsOver_mono π (le_iSup R i) z h

variable {π} (hπ : ∀ (g : Matrix.orthogonalGroup (Fin n) ℝ) p, π (g • p) = π p)

include hπ

/-- The simplices over a subcomplex are stable under the orthogonal group. -/
theorem isStable_simplicesOver (R : (extComplex X).Subcomplex) :
    IsStable (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) (simplicesOver π R) := by
  intro c g u hu
  have e : π.comp (show C(ExtSimplex c.unop.len, P) from
        smulApp (extComplex (Matrix.orthogonalGroup (Fin n) ℝ)) (extComplex P) g u) =
      π.comp (show C(ExtSimplex c.unop.len, P) from u) := ContinuousMap.ext fun s => hπ _ _
  exact mem_simplicesOver.2 (e ▸ hu)

/-- Related pairs have second entries with the same projection. -/
theorem comp_eq_of_rel {d : Local.Index n} {l : SimplexCategoryᵒᵖ}
    {z w : ((Functor.uncurry.obj (PBordFrGamma n n)).obj d).obj l × (extComplex P).obj l}
    (h : PairOrbit.Rel (extComplex (Matrix.orthogonalGroup (Fin n) ℝ))
      (Functor.uncurry.obj (PBordFrGamma n n)) (extComplex P) d l z w) :
    π.comp (show C(ExtSimplex l.unop.len, P) from w.2) =
      π.comp (show C(ExtSimplex l.unop.len, P) from z.2) := by
  obtain ⟨g, rfl⟩ := h
  exact ContinuousMap.ext fun s => hπ _ _

/-- An orbit lies over `R` when the second entry of any representative does. -/
theorem mem_pointOrbitsOver_mk {R : (extComplex X).Subcomplex} {d : Local.Index n}
    {l : SimplexCategoryᵒᵖ} (x : ((Functor.uncurry.obj (PBordFrGamma n n)).obj d).obj l)
    (u : (extComplex P).obj l) :
    (pointOrbitsOver π R).Mem (d := d) (l := l) (Quot.mk _ (x, u)) ↔
      π.comp (show C(ExtSimplex l.unop.len, P) from u) ∈ R.obj l := by
  refine ⟨?_, fun h => ⟨x, u, rfl, h⟩⟩
  rintro ⟨x', u', e, hu⟩
  have key := congrArg (Quot.lift (fun z => π.comp (show C(ExtSimplex l.unop.len, P) from z.2))
    fun z w h => (comp_eq_of_rel hπ h).symm) e
  exact Eq.mpr (congrArg (· ∈ R.obj l) key) hu

/-- The orbits over an intersection of two subcomplexes. -/
theorem pointOrbitsOver_inf (R R' : (extComplex X).Subcomplex) :
    pointOrbitsOver (n := n) π (R ⊓ R') =
      Local.Sub.inter (pointOrbitsOver π R) (pointOrbitsOver π R') := by
  refine le_antisymm (fun d l z h => ⟨pointOrbitsOver_mono π inf_le_left z h,
    pointOrbitsOver_mono π inf_le_right z h⟩) ?_
  rintro d l _ ⟨⟨x, u, rfl, hu⟩, h⟩
  exact ⟨x, u, rfl, hu, (mem_pointOrbitsOver_mk hπ x u).1 h⟩

end CobordismLow
